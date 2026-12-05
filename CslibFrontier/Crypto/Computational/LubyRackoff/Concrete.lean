/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LubyRackoff
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Choose
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Positivity

/-!
# Concrete `(t, q, ε)` security for three- and four-round Luby–Rackoff ciphers

This module lifts the concrete random-round birthday bounds and multi-key hybrid reductions of
`CslibFrontier/Crypto/Computational/LubyRackoff.lean` and
`CslibFrontier/Crypto/Computational/PseudorandomFunction/MultiKey.lean` into the concrete
`Game.IndistinguishableWithin` / `Game.WithinTimeAndQueries` framework of
`CslibFrontier/Crypto/Game/Concrete.lean`, without modifying existing source files or introducing
new hardness assumption predicates.

## Main results

* `Cslib.Crypto.isQueryBounded_lubyRackoffAdversary`,
  `Cslib.Crypto.isQueryBounded_strongLubyRackoffAdversary`,
  `Cslib.Crypto.isQueryBounded_prfMultiReduction`: exact query-blowup factors (`3 * q`, `4 * q`,
  and `q`) for the Luby–Rackoff and multi-key hybrid reductions.
* `Cslib.Crypto.indistinguishableWithin_lubyRackoffRandomRounds_prpIdealGame`,
  `Cslib.Crypto.indistinguishableWithin_lubyRackoff4RandomRounds_strongPRPIdealGame`: concrete
  `(t, q, ε)` `Game.IndistinguishableWithin` (`WithinTimeAndQueries`) bounds for three- and
  four-round random Feistel networks against uniform permutations.
* `Cslib.Crypto.advantage_lubyRackoffCipher_le`,
  `Cslib.Crypto.advantage_lubyRackoff4Cipher_strongPRP_le`: finite-level keyed concrete bounds
  combining the multi-key hybrid PRF advantages with the explicit birthday error terms.
* `Cslib.Crypto.indistinguishableWithin_lubyRackoffCipher_of_prfQueries`,
  `Cslib.Crypto.indistinguishableWithin_lubyRackoff4Cipher_strongPRP_of_prfQueries`: concrete
  `(t, q, ε)` PRP and strong-PRP security of the three- and four-round Luby–Rackoff ciphers
  against any concrete query-bounded PRF.
* `Cslib.Crypto.advantage_lubyRackoffCipher_le_of_withinTimeAndQueries`,
  `Cslib.Crypto.advantage_lubyRackoff4Cipher_strongPRP_le_of_withinTimeAndQueries`: concrete
  `(t, q, ε)` reduction transfers under `WithinTimeAndQueries` PRF security.
* `Cslib.Crypto.prp_lubyRackoffCipher_of_withinTimeAndQueries`,
  `Cslib.Crypto.strongPRP_lubyRackoff4Cipher_of_withinTimeAndQueries`,
  `Cslib.Crypto.prp_lubyRackoff4Cipher_of_withinTimeAndQueries`: asymptotic `PRP` and `StrongPRP`
  recovery from concrete `(t, q, ε)` PRF security.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 4.5, Theorem 4.9.
* [M. Luby, C. Rackoff, *How to Construct Pseudorandom Permutations from Pseudorandom
  Functions*][LubyRackoff1988].
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Birthday helpers and query budgets -/

private theorem inv_two_pow_sq_le (n : ℕ) :
    (((2 : ℝ≥0) ^ n)⁻¹) ^ 2 ≤ ((2 : ℝ≥0) ^ n)⁻¹ := by
  have h1 : ((2 : ℝ≥0) ^ n)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  simpa using pow_le_pow_of_le_one zero_le h1 (by decide : 1 ≤ 2)

private theorem birthday_nnreal_le (a b n q : ℕ) :
    (a : ℝ≥0) * (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
      (b : ℝ≥0) * (q.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2 ≤
      ((a + b : ℕ) : ℝ≥0) * (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ := by
  have hsq : (b : ℝ≥0) * (q.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2 ≤
      (b : ℝ≥0) * (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ := by
    gcongr
    exact inv_two_pow_sq_le n
  calc
    (a : ℝ≥0) * (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
        (b : ℝ≥0) * (q.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2
      ≤ (a : ℝ≥0) * (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          (b : ℝ≥0) * (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ := add_le_add_right hsq _
    _ = ((a + b : ℕ) : ℝ≥0) * (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ := by
          simp only [Nat.cast_add, add_mul]

/-- Each Feistel round query issues at most `1` external PRF query. -/
theorem isQueryBounded_feistelRoundQuery {t : ℕ} (i : Fin t) (n : ℕ) (block : List Bool) :
    (feistelRoundQuery i n block).IsQueryBounded 1 := by
  simp only [feistelRoundQuery, ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

/-- Each inverse Feistel round query issues at most `1` external PRF query. -/
theorem isQueryBounded_feistelInvRoundQuery {t : ℕ} (i : Fin t) (n : ℕ) (block : List Bool) :
    (feistelInvRoundQuery i n block).IsQueryBounded 1 := by
  simp only [feistelInvRoundQuery, ProbOracleComp.IsQueryBounded,
    OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

/-- Evaluating `feistelNetworkQuery rounds n block` issues at most `rounds.length` PRF queries. -/
theorem isQueryBounded_feistelNetworkQuery {t : ℕ} (rounds : List (Fin t)) (n : ℕ)
    (block : List Bool) : (feistelNetworkQuery rounds n block).IsQueryBounded rounds.length := by
  induction rounds generalizing block with
  | nil => exact OracleComp.IsCostBounded.pure block 0
  | cons i rounds ih =>
    rw [feistelNetworkQuery, List.foldlM_cons, List.length_cons, Nat.add_comm]
    exact (isQueryBounded_feistelRoundQuery i n block).bind fun word => ih word

/-- Evaluating `feistelNetworkInvQuery rounds n block` issues at most `rounds.length` queries. -/
theorem isQueryBounded_feistelNetworkInvQuery {t : ℕ} (rounds : List (Fin t)) (n : ℕ)
    (block : List Bool) : (feistelNetworkInvQuery rounds n block).IsQueryBounded rounds.length := by
  induction rounds generalizing block with
  | nil => exact OracleComp.IsCostBounded.pure block 0
  | cons i rounds ih =>
    rw [feistelNetworkInvQuery, List.foldrM_cons, List.length_cons]
    exact (ih block).bind fun word => isQueryBounded_feistelInvRoundQuery i n word

private theorem interpret_sumHandler_isQueryBounded {Operation External β : Type}
    {handler : Operation × List Bool → WordOracleComp External (List Bool)} {c q : ℕ}
    (hhandler : ∀ req, (handler req).IsQueryBounded c)
    {program : WordOracleComp Operation β} (hq : program.IsQueryBounded q) :
    (OracleComp.interpret (OracleComp.sumHandler
      (fun k => ProbOracleComp.sample (ProbComp.unifFin k)) handler) program).IsQueryBounded
      (q * c) := by
  have hscaled := OracleComp.IsCostBounded.mul_of_le
    (cost' := Sum.elim (fun _ => 0) (fun _ => c)) (c := c) hq
    fun req => by cases req <;> simp
  change OracleComp.IsCostBounded _ _ (q * c)
  refine hscaled.interpret fun req => ?_
  rcases req with k | req
  · dsimp only [OracleComp.sumHandler, Sum.elim_inl]
    exact ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin k)
  · exact hhandler req

/-- The three-round Luby–Rackoff adapter `lubyRackoffAdversary` multiplies the query count by at
most `3` (`3 * q` PRF queries for a `q`-query PRP adversary). -/
theorem isQueryBounded_lubyRackoffAdversary {adversary : OracleDistinguisher} {n q : ℕ}
    (hq : (adversary n []).IsQueryBounded q) :
    (lubyRackoffAdversary adversary n []).IsQueryBounded (3 * q) := by
  rw [Nat.mul_comm]
  refine interpret_sumHandler_isQueryBounded (fun req => ?_) hq
  dsimp only [lubyRackoffQuery]
  split_ifs
  · exact isQueryBounded_feistelNetworkQuery [0, 1, 2] n req.2
  · exact OracleComp.IsCostBounded.pure [] 3

/-- The four-round bidirectional Luby–Rackoff adapter `strongLubyRackoffAdversary` multiplies the
query count by at most `4`. -/
theorem isQueryBounded_strongLubyRackoffAdversary {adversary : StrongPRPDistinguisher} {n q : ℕ}
    (hq : (adversary n []).IsQueryBounded q) :
    (strongLubyRackoffAdversary adversary n []).IsQueryBounded (4 * q) := by
  rw [Nat.mul_comm]
  refine interpret_sumHandler_isQueryBounded (fun ⟨inv, block⟩ => ?_) hq
  dsimp only [strongLubyRackoffQuery]
  split_ifs
  · exact isQueryBounded_feistelNetworkInvQuery [0, 1, 2, 3] n block
  · exact isQueryBounded_feistelNetworkQuery [0, 1, 2, 3] n block
  · exact OracleComp.IsCostBounded.pure [] 4

/-- `liftForwardDistinguisher blockLen adversary` preserves query count `q`. -/
theorem isQueryBounded_liftForwardDistinguisher (blockLen : ℕ → ℕ)
    {adversary : OracleDistinguisher} {n q : ℕ} (hq : (adversary n []).IsQueryBounded q) :
    (liftForwardDistinguisher blockLen adversary n []).IsQueryBounded q := by
  simp only [liftForwardDistinguisher, ProbOracleComp.IsQueryBounded,
    OracleComp.isCostBounded_map_iff]
  refine ProbOracleComp.IsCostBounded.run_interpret (fun req () => ?_) hq ()
  dsimp only [StateT.run]
  simp only [OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

/-- Each multi-key hybrid reduction `prfMultiReduction family t j adversary` forwards only channel
`j` and answers all other channels locally, preserving the query count `q`. -/
theorem isQueryBounded_prfMultiReduction (family : List Bool → List Bool → List Bool)
    (t j : ℕ) (adversary : MultiKeyDistinguisher t) {n q : ℕ}
    (hq : (adversary n []).IsQueryBounded q) :
    (prfMultiReduction family t j adversary n []).IsQueryBounded q := by
  refine ((ProbOracleComp.IsQueryBounded.sample (BitString.sampleList (t * n))).bind
    (m := q) fun key => ?_).mono (Nat.zero_add q).le
  simp only [OracleComp.isCostBounded_map_iff]
  refine ProbOracleComp.IsCostBounded.run_interpret (fun req cache => ?_) hq []
  dsimp only [prfMultiHandler, StateT.run]
  split_ifs
  · exact (ProbOracleComp.IsQueryBounded.sample
      (memoize (fun _ => BitString.sampleList n) (req.1, req.2) cache)).mono (Nat.zero_le 1)
  · exact OracleComp.IsCostBounded.pure ([], cache) 1
  · simp only [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _
  · exact OracleComp.IsCostBounded.pure (_, cache) 1

/-! ### Real-game reduction equalities without asymptotic PRF assumptions -/

private theorem run_feistelNetworkQuery {t : ℕ} (rounds : List (Fin t)) (n : ℕ)
    (block : List Bool) (g : Fin t × List Bool → List Bool) :
    ProbOracleComp.run (feistelNetworkQuery rounds n block) (fun req => pure (g req)) =
      pure (feistelNetworkWord (rounds.map fun i x => (g (i, x)).take n) n block) := by
  induction rounds generalizing block with
  | nil => rfl
  | cons i rounds ih =>
    rw [feistelNetworkQuery, List.foldlM_cons, ProbOracleComp.run_bind]
    have hstep : ProbOracleComp.run (feistelRoundQuery i n block) (fun req => pure (g req)) =
        pure (feistelRoundWord (fun x => (g (i, x)).take n) n block) := by
      simp [feistelRoundQuery, feistelRoundWord]
    rw [hstep, pure_bind]
    exact ih _

private theorem run_feistelNetworkInvQuery {t : ℕ} (rounds : List (Fin t)) (n : ℕ)
    (block : List Bool) (g : Fin t × List Bool → List Bool) :
    ProbOracleComp.run (feistelNetworkInvQuery rounds n block) (fun req => pure (g req)) =
      pure (feistelNetworkWordInv (rounds.map fun i x => (g (i, x)).take n) n block) := by
  induction rounds generalizing block with
  | nil => rfl
  | cons i rounds ih =>
    unfold feistelNetworkInvQuery at ih
    rw [feistelNetworkInvQuery, List.foldrM_cons, ProbOracleComp.run_bind, ih, pure_bind]
    simp [feistelInvRoundQuery, feistelInvRoundWord, feistelNetworkWordInv]

private theorem feistelRoundWord_prfOracle_eq {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {t n : ℕ} {key block : List Bool} (hkey : key.length = t * n)
    (hblock : block.length = 2 * n) {i : Fin t} :
    feistelRoundWord (fun x => (prfOracle family n (keyBlock n i.val key) x).take n) n block =
      feistelRoundWord (family (keyBlock n i.val key)) n block ∧
      (feistelRoundWord (family (keyBlock n i.val key)) n block).length = 2 * n := by
  have hk := length_keyBlock hkey i.isLt
  have hdrop : (block.drop n).length = n := by simp [hblock]; omega
  have hfam : (family (keyBlock n i.val key) (block.drop n)).length = n :=
    (hlen _ _ (hdrop.trans hk.symm)).trans hk
  refine ⟨?_, ?_⟩
  · simp [feistelRoundWord, prfOracle, hdrop, List.take_of_length_le hfam.le]
  · simp [feistelRoundWord, hblock, hfam]; omega

private theorem feistelInvRoundWord_prfOracle_eq {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {t n : ℕ} {key block : List Bool} (hkey : key.length = t * n)
    (hblock : block.length = 2 * n) {i : Fin t} :
    feistelInvRoundWord (fun x => (prfOracle family n (keyBlock n i.val key) x).take n) n block =
      feistelInvRoundWord (family (keyBlock n i.val key)) n block ∧
      (feistelInvRoundWord (family (keyBlock n i.val key)) n block).length = 2 * n := by
  have hk := length_keyBlock hkey i.isLt
  have htake : (block.take n).length = n := by simp [hblock]; omega
  have hfam : (family (keyBlock n i.val key) (block.take n)).length = n :=
    (hlen _ _ (htake.trans hk.symm)).trans hk
  refine ⟨?_, ?_⟩
  · simp [feistelInvRoundWord, prfOracle, htake, List.take_of_length_le hfam.le]
  · simp [feistelInvRoundWord, hblock, hfam]; omega

private theorem feistelNetworkWord_prfOracle_eq {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {t n : ℕ} (rounds : List (Fin t)) {key block : List Bool} (hkey : key.length = t * n)
    (hblock : block.length = 2 * n) :
    feistelNetworkWord
        (rounds.map fun i x => (prfOracle family n (keyBlock n i.val key) x).take n) n block =
      feistelNetworkWord (rounds.map fun i => family (keyBlock n i.val key)) n block := by
  induction rounds generalizing block with
  | nil => rfl
  | cons i rounds ih =>
    have hstep := feistelRoundWord_prfOracle_eq hlen hkey hblock (i := i)
    simp only [feistelNetworkWord, List.map_cons, List.foldl_cons] at ih ⊢
    rw [hstep.1]
    exact ih hstep.2

private theorem feistelNetworkWordInv_prfOracle_eq {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {t n : ℕ} (rounds : List (Fin t)) {key block : List Bool} (hkey : key.length = t * n)
    (hblock : block.length = 2 * n) :
    feistelNetworkWordInv
        (rounds.map fun i x => (prfOracle family n (keyBlock n i.val key) x).take n) n block =
      feistelNetworkWordInv (rounds.map fun i => family (keyBlock n i.val key)) n block ∧
      (feistelNetworkWordInv (rounds.map fun i => family (keyBlock n i.val key)) n block).length =
        2 * n := by
  induction rounds generalizing block with
  | nil => exact ⟨rfl, hblock⟩
  | cons i rounds ih =>
    have hrest := ih hblock
    have hstep := feistelInvRoundWord_prfOracle_eq hlen hkey hrest.2 (i := i)
    simp only [feistelNetworkWordInv, List.map_cons, List.foldr_cons] at hrest ⊢
    rw [hrest.1]
    exact hstep

/-- Real-game equivalence for the three-round Luby–Rackoff cipher requiring only deterministic
polynomial-time computability and length preservation of `family`. -/
theorem eval_prpRealGame_lubyRackoffCipher_of_length_eq
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval ((lubyRackoffCipher family hpoly hlen).prpRealGame adversary n) =
      ProbComp.eval (prfMultiRealGame family 3 (lubyRackoffAdversary adversary) n) := by
  simp only [BlockCipher.prpRealGame, lubyRackoffCipher, prfMultiRealGame, ProbComp.eval_bind,
    BitString.eval_sampleList, lubyRackoffAdversary]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
  have hk : key.length = 3 * n := BitString.length_of_mem_support_uniformList hkey
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate, ProbOracleComp.run_simulate,
    ProbOracleComp.eval_run, ProbOracleComp.eval_run]
  congr 2; funext ⟨⟨⟩, block⟩
  dsimp only [lubyRackoffQuery, BlockCipher.prpOracle, lubyRackoffEncrypt]
  split_ifs with hblock
  · rw [run_feistelNetworkQuery]
    exact congrArg ProbComp.eval
      (congrArg pure (feistelNetworkWord_prfOracle_eq hlen [0, 1, 2] hk hblock).symm)
  · simp [ProbOracleComp.run_pure]

/-- Real-game equivalence for the four-round Luby–Rackoff cipher requiring only deterministic
polynomial-time computability and length preservation of `family`. -/
theorem eval_strongPRPRealGame_lubyRackoff4Cipher_of_length_eq
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : StrongPRPDistinguisher) (n : ℕ) :
    ProbComp.eval ((lubyRackoff4Cipher family hpoly hlen).strongPRPRealGame adversary n) =
      ProbComp.eval (prfMultiRealGame family 4 (strongLubyRackoffAdversary adversary) n) := by
  simp only [BlockCipher.strongPRPRealGame, lubyRackoff4Cipher, prfMultiRealGame,
    ProbComp.eval_bind, BitString.eval_sampleList, strongLubyRackoffAdversary]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
  have hk : key.length = 4 * n := BitString.length_of_mem_support_uniformList hkey
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate, ProbOracleComp.run_simulate,
    ProbOracleComp.eval_run, ProbOracleComp.eval_run]
  congr 2; funext ⟨inverse, block⟩
  dsimp only [strongLubyRackoffQuery, BlockCipher.strongPRPOracle, lubyRackoff4Encrypt,
    lubyRackoff4Decrypt]
  by_cases hblock : block.length = 2 * n
  · cases inverse <;> simp only [hblock, Bool.false_eq_true, ↓reduceIte]
    · rw [run_feistelNetworkQuery]
      exact congrArg ProbComp.eval
        (congrArg pure (feistelNetworkWord_prfOracle_eq hlen [0, 1, 2, 3] hk hblock).symm)
    · rw [run_feistelNetworkInvQuery]
      exact congrArg ProbComp.eval
        (congrArg pure (feistelNetworkWordInv_prfOracle_eq hlen [0, 1, 2, 3] hk hblock).1.symm)
  · simp [hblock, ProbOracleComp.run_pure]

/-! ### Concrete random-rounds bounds (`Game.IndistinguishableWithin`) -/

/-- Query-bounded concrete security of three independent uniform random Feistel rounds against a
uniform `2 * n`-bit permutation (`2 * Q.choose 2 / 2^n + Q.choose 2 / 4^n`). -/
theorem indistinguishableWithin_lubyRackoffRandomRounds_prpIdealGame_queries :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfMultiIdealGame 3 (lubyRackoffAdversary adversary) n))
      (fun adversary n => ProbComp.eval (prpIdealGame (fun n => 2 * n) adversary n))
      Game.WithinQueries
      (fun n Q => 2 * (Q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
        (Q.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2) := by
  intro n Q adversary hQ
  have h := advantage_lubyRackoffRandomRounds_prpIdealGame_le adversary n Q hQ
  rw [← NNReal.coe_le_coe]
  push_cast
  exact h

/-- Concrete `(t, q, ε)` `Game.IndistinguishableWithin` bound for three independent uniform random
Feistel rounds against a uniform `2 * n`-bit permutation under `WithinTimeAndQueries`. -/
theorem indistinguishableWithin_lubyRackoffRandomRounds_prpIdealGame :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfMultiIdealGame 3 (lubyRackoffAdversary adversary) n))
      (fun adversary n => ProbComp.eval (prpIdealGame (fun n => 2 * n) adversary n))
      (Game.WithinTimeAndQueries encBool)
      (fun n r => 2 * (r.2.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
        (r.2.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2) :=
  fun n r adversary ⟨_, hq⟩ =>
    indistinguishableWithin_lubyRackoffRandomRounds_prpIdealGame_queries n r.2 adversary hq

/-- Simplified `3 * q.choose 2 / 2^n` concrete `(t, q, ε)` bound for three uniform random Feistel
rounds. -/
theorem indistinguishableWithin_lubyRackoffRandomRounds_prpIdealGame_three :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfMultiIdealGame 3 (lubyRackoffAdversary adversary) n))
      (fun adversary n => ProbComp.eval (prpIdealGame (fun n => 2 * n) adversary n))
      (Game.WithinTimeAndQueries encBool)
      (fun n r => 3 * (r.2.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹) :=
  indistinguishableWithin_lubyRackoffRandomRounds_prpIdealGame.mono fun n r => by
    simpa only [Nat.cast_ofNat, Nat.cast_one, one_mul, Nat.reduceAdd] using
      birthday_nnreal_le 2 1 n r.2

/-- Query-bounded concrete strong-PRP security of four independent uniform random Feistel rounds
against a uniform `2 * n`-bit permutation (`2 * Q.choose 2 / 2^n + 2 * Q.choose 2 / 4^n`). -/
theorem indistinguishableWithin_lubyRackoff4RandomRounds_strongPRPIdealGame_queries :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (prfMultiIdealGame 4 (strongLubyRackoffAdversary adversary) n))
      (fun adversary n => ProbComp.eval (strongPRPIdealGame (fun n => 2 * n) adversary n))
      Game.WithinQueries
      (fun n Q => 2 * (Q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
        2 * (Q.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2) := by
  intro n Q adversary hQ
  have h := advantage_lubyRackoff4RandomRounds_strongPRPIdealGame_le adversary n Q hQ
  rw [← NNReal.coe_le_coe]
  push_cast
  exact h

/-- Concrete `(t, q, ε)` `Game.IndistinguishableWithin` bound for four independent uniform random
Feistel rounds against a bidirectional uniform permutation under `WithinTimeAndQueries`. -/
theorem indistinguishableWithin_lubyRackoff4RandomRounds_strongPRPIdealGame :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (prfMultiIdealGame 4 (strongLubyRackoffAdversary adversary) n))
      (fun adversary n => ProbComp.eval (strongPRPIdealGame (fun n => 2 * n) adversary n))
      (Game.WithinTimeAndQueries encBool)
      (fun n r => 2 * (r.2.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
        2 * (r.2.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2) :=
  fun n r adversary ⟨_, hq⟩ =>
    indistinguishableWithin_lubyRackoff4RandomRounds_strongPRPIdealGame_queries n r.2 adversary hq

/-- Simplified `4 * q.choose 2 / 2^n` concrete `(t, q, ε)` bound for four uniform random Feistel
rounds in the strong-PRP experiment. -/
theorem indistinguishableWithin_lubyRackoff4RandomRounds_strongPRPIdealGame_four :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (prfMultiIdealGame 4 (strongLubyRackoffAdversary adversary) n))
      (fun adversary n => ProbComp.eval (strongPRPIdealGame (fun n => 2 * n) adversary n))
      (Game.WithinTimeAndQueries encBool)
      (fun n r => 4 * (r.2.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹) :=
  indistinguishableWithin_lubyRackoff4RandomRounds_strongPRPIdealGame.mono fun n r => by
    simpa only [Nat.cast_ofNat, Nat.reduceAdd] using birthday_nnreal_le 2 2 n r.2

/-! ### Keyed concrete hybrid bounds and reductions -/

/-- **Concrete three-round Luby–Rackoff PRP advantage bound**: for any length-preserving,
polynomial-time `family`, security level `n`, and `q`-query adversary, the PRP advantage of
`lubyRackoffCipher` is at most the sum of the three hybrid PRF advantages plus
`2 * q.choose 2 / 2^n + q.choose 2 / 4^n`. Each hybrid reduction makes at most `3 * q` queries. -/
theorem advantage_lubyRackoffCipher_le
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : OracleDistinguisher) {n q : ℕ} (hq : (adversary n []).IsQueryBounded q) :
    Game.advantage
        (ProbComp.eval ((lubyRackoffCipher family hpoly hlen).prpRealGame adversary n))
        (ProbComp.eval (prpIdealGame (fun n => 2 * n) adversary n)) ≤
      (∑ j ∈ Finset.range 3,
        Game.advantage
          (ProbComp.eval
            (prfRealGame id family (prfMultiReduction family 3 j (lubyRackoffAdversary adversary))
              n))
          (ProbComp.eval
            (prfIdealGame id id (prfMultiReduction family 3 j (lubyRackoffAdversary adversary))
              n))) +
      (2 * (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
        (q.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2) := by
  have hreal : Game.advantage
      (ProbComp.eval ((lubyRackoffCipher family hpoly hlen).prpRealGame adversary n))
      (ProbComp.eval (prfMultiIdealGame 3 (lubyRackoffAdversary adversary) n)) ≤
      ∑ j ∈ Finset.range 3,
        Game.advantage
          (ProbComp.eval
            (prfRealGame id family (prfMultiReduction family 3 j (lubyRackoffAdversary adversary))
              n))
          (ProbComp.eval
            (prfIdealGame id id (prfMultiReduction family 3 j (lubyRackoffAdversary adversary))
              n)) := by
    rw [eval_prpRealGame_lubyRackoffCipher_of_length_eq hpoly hlen]
    exact advantage_prfMultiRealGame_prfMultiIdealGame_le hlen (lubyRackoffAdversary adversary) n
  exact (Game.advantage_triangle _ _ _).trans (add_le_add hreal
    (indistinguishableWithin_lubyRackoffRandomRounds_prpIdealGame_queries n q adversary hq))

/-- **Concrete four-round Luby–Rackoff strong-PRP advantage bound**: for any length-preserving,
polynomial-time `family`, security level `n`, and `q`-query bidirectional adversary, the strong-PRP
advantage of `lubyRackoff4Cipher` is at most the sum of the four hybrid PRF advantages plus
`2 * q.choose 2 / 2^n + 2 * q.choose 2 / 4^n`. Each hybrid reduction makes at most `4 * q`
queries. -/
theorem advantage_lubyRackoff4Cipher_strongPRP_le
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : StrongPRPDistinguisher) {n q : ℕ} (hq : (adversary n []).IsQueryBounded q) :
    Game.advantage
        (ProbComp.eval ((lubyRackoff4Cipher family hpoly hlen).strongPRPRealGame adversary n))
        (ProbComp.eval (strongPRPIdealGame (fun n => 2 * n) adversary n)) ≤
      (∑ j ∈ Finset.range 4,
        Game.advantage
          (ProbComp.eval
            (prfRealGame id family
              (prfMultiReduction family 4 j (strongLubyRackoffAdversary adversary)) n))
          (ProbComp.eval
            (prfIdealGame id id
              (prfMultiReduction family 4 j (strongLubyRackoffAdversary adversary)) n))) +
      (2 * (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
        2 * (q.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2) := by
  have hreal : Game.advantage
      (ProbComp.eval ((lubyRackoff4Cipher family hpoly hlen).strongPRPRealGame adversary n))
      (ProbComp.eval (prfMultiIdealGame 4 (strongLubyRackoffAdversary adversary) n)) ≤
      ∑ j ∈ Finset.range 4,
        Game.advantage
          (ProbComp.eval
            (prfRealGame id family
              (prfMultiReduction family 4 j (strongLubyRackoffAdversary adversary)) n))
          (ProbComp.eval
            (prfIdealGame id id
              (prfMultiReduction family 4 j (strongLubyRackoffAdversary adversary)) n)) := by
    rw [eval_strongPRPRealGame_lubyRackoff4Cipher_of_length_eq hpoly hlen]
    exact advantage_prfMultiRealGame_prfMultiIdealGame_le hlen
      (strongLubyRackoffAdversary adversary) n
  exact (Game.advantage_triangle _ _ _).trans (add_le_add hreal
    (indistinguishableWithin_lubyRackoff4RandomRounds_strongPRPIdealGame_queries n q adversary hq))

/-- Concrete query-bounded multi-key PRF security: `t` independent keys of a `(q, ε_prf)`-secure
PRF are concretely indistinguishable from `t` independent random functions with error
`t * ε_prf n q`. -/
theorem indistinguishableWithin_prfMultiRealGame_prfMultiIdealGame_queries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (t : ℕ) {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfMultiRealGame family t adversary n))
      (fun adversary n => ProbComp.eval (prfMultiIdealGame t adversary n))
      Game.WithinQueries (fun n q => t * ε_prf n q) := by
  intro n q adversary hq
  refine (advantage_prfMultiRealGame_prfMultiIdealGame_le hlen adversary n).trans ?_
  calc ∑ j ∈ Finset.range t,
      Game.advantage
        (ProbComp.eval (prfRealGame id family (prfMultiReduction family t j adversary) n))
        (ProbComp.eval (prfIdealGame id id (prfMultiReduction family t j adversary) n))
      ≤ ∑ _j ∈ Finset.range t, ε_prf n q :=
        Finset.sum_le_sum fun j _ =>
          hprf n q _ (isQueryBounded_prfMultiReduction family t j adversary hq)
    _ = t * ε_prf n q := by simp

/-- Query-bounded concrete three-round Luby–Rackoff PRP security against a query-bounded PRF. -/
theorem indistinguishableWithin_lubyRackoffCipher_queries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval ((lubyRackoffCipher family hpoly hlen).prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame (fun n => 2 * n) adversary n))
      Game.WithinQueries
      (fun n q => 3 * ε_prf n (3 * q) +
        (2 * (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          (q.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2)) := by
  intro n q adversary hq
  refine (advantage_lubyRackoffCipher_le hpoly hlen adversary hq).trans (add_le_add ?_ le_rfl)
  calc ∑ j ∈ Finset.range 3,
      Game.advantage
        (ProbComp.eval
          (prfRealGame id family (prfMultiReduction family 3 j (lubyRackoffAdversary adversary)) n))
        (ProbComp.eval
          (prfIdealGame id id (prfMultiReduction family 3 j (lubyRackoffAdversary adversary)) n))
      ≤ ∑ _j ∈ Finset.range 3, ε_prf n (3 * q) :=
        Finset.sum_le_sum fun j _ =>
          hprf n (3 * q) _ (isQueryBounded_prfMultiReduction family 3 j _
            (isQueryBounded_lubyRackoffAdversary hq))
    _ = 3 * ε_prf n (3 * q) := by simp

/-- Concrete `(t, q, ε)` `WithinTimeAndQueries` three-round Luby–Rackoff PRP security against a
query-bounded PRF. -/
theorem indistinguishableWithin_lubyRackoffCipher_of_prfQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval ((lubyRackoffCipher family hpoly hlen).prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame (fun n => 2 * n) adversary n))
      (Game.WithinTimeAndQueries encBool)
      (fun n r => 3 * ε_prf n (3 * r.2) +
        (2 * (r.2.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          (r.2.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2)) :=
  fun n r adversary ⟨_, hq⟩ =>
    indistinguishableWithin_lubyRackoffCipher_queries hpoly hlen hprf n r.2 adversary hq

/-- Query-bounded concrete four-round Luby–Rackoff strong-PRP security against a query-bounded
PRF. -/
theorem indistinguishableWithin_lubyRackoff4Cipher_strongPRP_queries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval ((lubyRackoff4Cipher family hpoly hlen).strongPRPRealGame adversary n))
      (fun adversary n => ProbComp.eval (strongPRPIdealGame (fun n => 2 * n) adversary n))
      Game.WithinQueries
      (fun n q => 4 * ε_prf n (4 * q) +
        (2 * (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          2 * (q.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2)) := by
  intro n q adversary hq
  refine (advantage_lubyRackoff4Cipher_strongPRP_le hpoly hlen adversary hq).trans
    (add_le_add ?_ le_rfl)
  calc ∑ j ∈ Finset.range 4,
      Game.advantage
        (ProbComp.eval
          (prfRealGame id family
            (prfMultiReduction family 4 j (strongLubyRackoffAdversary adversary)) n))
        (ProbComp.eval
          (prfIdealGame id id
            (prfMultiReduction family 4 j (strongLubyRackoffAdversary adversary)) n))
      ≤ ∑ _j ∈ Finset.range 4, ε_prf n (4 * q) :=
        Finset.sum_le_sum fun j _ =>
          hprf n (4 * q) _ (isQueryBounded_prfMultiReduction family 4 j _
            (isQueryBounded_strongLubyRackoffAdversary hq))
    _ = 4 * ε_prf n (4 * q) := by simp

/-- Concrete `(t, q, ε)` `WithinTimeAndQueries` four-round Luby–Rackoff strong-PRP security against
a query-bounded PRF. -/
theorem indistinguishableWithin_lubyRackoff4Cipher_strongPRP_of_prfQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval ((lubyRackoff4Cipher family hpoly hlen).strongPRPRealGame adversary n))
      (fun adversary n => ProbComp.eval (strongPRPIdealGame (fun n => 2 * n) adversary n))
      (Game.WithinTimeAndQueries encBool)
      (fun n r => 4 * ε_prf n (4 * r.2) +
        (2 * (r.2.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          2 * (r.2.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2)) :=
  fun n r adversary ⟨_, hq⟩ =>
    indistinguishableWithin_lubyRackoff4Cipher_strongPRP_queries hpoly hlen hprf n r.2 adversary hq

/-- Concrete `(t, q, ε)` `WithinTimeAndQueries` four-round Luby–Rackoff chosen-plaintext PRP
security against a query-bounded PRF. -/
theorem indistinguishableWithin_lubyRackoff4Cipher_prp_of_prfQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval ((lubyRackoff4Cipher family hpoly hlen).prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame (fun n => 2 * n) adversary n))
      (Game.WithinTimeAndQueries encBool)
      (fun n r => 4 * ε_prf n (4 * r.2) +
        (2 * (r.2.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          2 * (r.2.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2)) := by
  intro n r adversary ⟨_, hq⟩
  dsimp only
  let E := lubyRackoff4Cipher family hpoly hlen
  have hreal := E.eval_strongPRPRealGame_liftForwardDistinguisher adversary n
  have hideal := eval_strongPRPIdealGame_liftForwardDistinguisher E.blockLen adversary n
  change ProbComp.eval (E.strongPRPRealGame (liftForwardDistinguisher E.blockLen adversary) n) =
      ProbComp.eval (E.prpRealGame adversary n) at hreal
  change ProbComp.eval
      (strongPRPIdealGame (fun n => 2 * n)
        (liftForwardDistinguisher (fun n => 2 * n) adversary) n) =
      ProbComp.eval (prpIdealGame (fun n => 2 * n) adversary n) at hideal
  rw [← hreal, ← hideal]
  exact indistinguishableWithin_lubyRackoff4Cipher_strongPRP_queries hpoly hlen hprf n r.2
    (liftForwardDistinguisher E.blockLen adversary)
    (isQueryBounded_liftForwardDistinguisher E.blockLen hq)

/-- **Concrete `(t, q, ε)` reduction bound for three-round Luby–Rackoff** against a PRF assumed
secure under `Game.WithinTimeAndQueries`: whenever the three hybrid reductions run within halting
step bounds `t_red j` at `n` and `adversary` makes at most `q` queries, the PRP advantage is at
most `(∑ j, ε_prf n (t_red j, 3 * q)) + 2 * q.choose 2 / 2^n + q.choose 2 / 4^n`. -/
theorem advantage_lubyRackoffCipher_le_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (adversary : OracleDistinguisher) {n q : ℕ} (hq : (adversary n []).IsQueryBounded q)
    (t_red : Fin 3 → ℕ)
    (ht : ∀ j : Fin 3, Game.WithinOracleTime encBool n (t_red j)
      (prfMultiReduction family 3 j.val (lubyRackoffAdversary adversary))) :
    Game.advantage
        (ProbComp.eval ((lubyRackoffCipher family hpoly hlen).prpRealGame adversary n))
        (ProbComp.eval (prpIdealGame (fun n => 2 * n) adversary n)) ≤
      (∑ j : Fin 3, ε_prf n (t_red j, 3 * q)) +
      (2 * (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
        (q.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2) := by
  refine (advantage_lubyRackoffCipher_le hpoly hlen adversary hq).trans (add_le_add ?_ le_rfl)
  rw [Fin.sum_univ_three, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [add_assoc]
  refine add_le_add ?_ (add_le_add ?_ ?_)
  · exact hprf n (t_red 0, 3 * q) _ ⟨ht 0, isQueryBounded_prfMultiReduction family 3 0 _
      (isQueryBounded_lubyRackoffAdversary hq)⟩
  · exact hprf n (t_red 1, 3 * q) _ ⟨ht 1, isQueryBounded_prfMultiReduction family 3 1 _
      (isQueryBounded_lubyRackoffAdversary hq)⟩
  · exact hprf n (t_red 2, 3 * q) _ ⟨ht 2, isQueryBounded_prfMultiReduction family 3 2 _
      (isQueryBounded_lubyRackoffAdversary hq)⟩

/-- **Concrete `(t, q, ε)` reduction bound for four-round Luby–Rackoff (strong PRP)** against a PRF
assumed secure under `Game.WithinTimeAndQueries`. -/
theorem advantage_lubyRackoff4Cipher_strongPRP_le_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (adversary : StrongPRPDistinguisher) {n q : ℕ} (hq : (adversary n []).IsQueryBounded q)
    (t_red : Fin 4 → ℕ)
    (ht : ∀ j : Fin 4, Game.WithinOracleTime encBool n (t_red j)
      (prfMultiReduction family 4 j.val (strongLubyRackoffAdversary adversary))) :
    Game.advantage
        (ProbComp.eval ((lubyRackoff4Cipher family hpoly hlen).strongPRPRealGame adversary n))
        (ProbComp.eval (strongPRPIdealGame (fun n => 2 * n) adversary n)) ≤
      (∑ j : Fin 4, ε_prf n (t_red j, 4 * q)) +
      (2 * (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
        2 * (q.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2) := by
  refine (advantage_lubyRackoff4Cipher_strongPRP_le hpoly hlen adversary hq).trans
    (add_le_add ?_ le_rfl)
  rw [Fin.sum_univ_four, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [add_assoc]
  refine add_le_add ?_ (add_le_add ?_ (add_le_add ?_ ?_))
  · exact hprf n (t_red 0, 4 * q) _ ⟨ht 0, isQueryBounded_prfMultiReduction family 4 0 _
      (isQueryBounded_strongLubyRackoffAdversary hq)⟩
  · exact hprf n (t_red 1, 4 * q) _ ⟨ht 1, isQueryBounded_prfMultiReduction family 4 1 _
      (isQueryBounded_strongLubyRackoffAdversary hq)⟩
  · exact hprf n (t_red 2, 4 * q) _ ⟨ht 2, isQueryBounded_prfMultiReduction family 4 2 _
      (isQueryBounded_strongLubyRackoffAdversary hq)⟩
  · exact hprf n (t_red 3, 4 * q) _ ⟨ht 3, isQueryBounded_prfMultiReduction family 4 3 _
      (isQueryBounded_strongLubyRackoffAdversary hq)⟩

/-! ### Asymptotic recovery from concrete `(t, q, ε)` security -/

/-- Recover an asymptotic `PseudorandomFunction` from deterministic polynomial-time computability,
length preservation, and concrete `Game.WithinTimeAndQueries` indistinguishability via
`Game.Indistinguishable.of_timeAndQueryBounded`. -/
theorem pseudorandomFunction_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε_prf n (T n, Q n))) :
    PseudorandomFunction family where
  polyTime := hpoly
  length_eq := hlen
  secure := Game.Indistinguishable.of_timeAndQueryBounded ε_prf hprf hneg

/-- Recover the three-round Luby–Rackoff `PRP` theorem directly from concrete `(t, q, ε)` PRF
security via `indistinguishableWithin_lubyRackoffRandomRounds_prpIdealGame_three`. -/
theorem prp_lubyRackoffCipher_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε_prf n (T n, Q n))) :
    (lubyRackoffCipher family hpoly hlen).PRP := by
  let hfamily : PseudorandomFunction family :=
    pseudorandomFunction_of_withinTimeAndQueries hpoly hlen hprf hneg
  have hreal : Game.Indistinguishable
      (fun adversary n =>
        ProbComp.eval ((lubyRackoffCipher family hpoly hlen).prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prfMultiIdealGame 3 (lubyRackoffAdversary adversary) n))
      (IsOraclePPT encBool) := by
    intro adversary hadv
    simpa only [eval_prpRealGame_lubyRackoffCipher hfamily] using
      hfamily.multiKey_constantCount 3 (lubyRackoffAdversary adversary)
        (isOraclePPT_lubyRackoffAdversary hadv)
  have hideal : Game.Indistinguishable
      (fun adversary n => ProbComp.eval (prfMultiIdealGame 3 (lubyRackoffAdversary adversary) n))
      (fun adversary n => ProbComp.eval (prpIdealGame (fun n => 2 * n) adversary n))
      (IsOraclePPT encBool) := by
    refine Game.Indistinguishable.of_timeAndQueryBounded _
      indistinguishableWithin_lubyRackoffRandomRounds_prpIdealGame_three ?_
    intro _ Q _ hQ
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
      negligible_inv_two_pow.polynomiallyBounded_mul
        ((PolynomiallyBounded.const 3).mul hQ.choose_two)
  exact hreal.trans hideal

/-- Recover the four-round Luby–Rackoff `StrongPRP` theorem directly from concrete `(t, q, ε)` PRF
security via `indistinguishableWithin_lubyRackoff4RandomRounds_strongPRPIdealGame_four`. -/
theorem strongPRP_lubyRackoff4Cipher_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε_prf n (T n, Q n))) :
    (lubyRackoff4Cipher family hpoly hlen).StrongPRP := by
  let hfamily : PseudorandomFunction family :=
    pseudorandomFunction_of_withinTimeAndQueries hpoly hlen hprf hneg
  have hreal : Game.Indistinguishable
      (fun adversary n =>
        ProbComp.eval
          ((lubyRackoff4Cipher family hpoly hlen).strongPRPRealGame adversary n))
      (fun adversary n =>
        ProbComp.eval (prfMultiIdealGame 4 (strongLubyRackoffAdversary adversary) n))
      (IsOraclePPT encBool) := by
    intro adversary hadv
    simpa only [eval_strongPRPRealGame_lubyRackoff4Cipher hfamily] using
      hfamily.multiKey_constantCount 4 (strongLubyRackoffAdversary adversary)
        (isOraclePPT_strongLubyRackoffAdversary hadv)
  have hideal : Game.Indistinguishable
      (fun adversary n =>
        ProbComp.eval (prfMultiIdealGame 4 (strongLubyRackoffAdversary adversary) n))
      (fun adversary n => ProbComp.eval (strongPRPIdealGame (fun n => 2 * n) adversary n))
      (IsOraclePPT encBool) := by
    refine Game.Indistinguishable.of_timeAndQueryBounded _
      indistinguishableWithin_lubyRackoff4RandomRounds_strongPRPIdealGame_four ?_
    intro _ Q _ hQ
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
      negligible_inv_two_pow.polynomiallyBounded_mul
        ((PolynomiallyBounded.const 4).mul hQ.choose_two)
  exact hreal.trans hideal

/-- Recover the four-round Luby–Rackoff `PRP` theorem directly from concrete `(t, q, ε)` PRF
security. -/
theorem prp_lubyRackoff4Cipher_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε_prf n (T n, Q n))) :
    (lubyRackoff4Cipher family hpoly hlen).PRP :=
  (strongPRP_lubyRackoff4Cipher_of_withinTimeAndQueries hpoly hlen hprf hneg).prp

end Cslib.Crypto
