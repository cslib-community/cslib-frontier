/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LubyRackoff
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale

/-!
# Concrete query-blowup certificates and finite reduction steps for Luby–Rackoff

This module supplies concrete finite-resource building blocks for three- and four-round
Luby–Rackoff ciphers (`CslibFrontier/Crypto/Computational/LubyRackoff.lean`), complementing the
generic multi-key concrete helpers in
`CslibFrontier/Crypto/Computational/PseudorandomFunction/MultiKeyConcrete.lean` and the
random-round / multi-key adapters in
`CslibFrontier/Crypto/Protocols/Cipher/FeistelNetworks/Concrete.lean`:

* Exact external-query blowup certificates (`isQueryBounded_feistelRoundQuery`,
  `isQueryBounded_feistelInvRoundQuery`, `isQueryBounded_feistelNetworkQuery`,
  `isQueryBounded_feistelNetworkInvQuery`, `isQueryBounded_lubyRackoffAdversary` (`3 * q`),
  `isQueryBounded_strongLubyRackoffAdversary` (`4 * q`), and
  `isQueryBounded_liftForwardDistinguisher` (`q`)).
* Finite-level keyed advantage inequalities (`advantage_lubyRackoffCipher_le`,
  `advantage_lubyRackoff4Cipher_strongPRP_le`) relating `lubyRackoffCipher.prpRealGame` /
  `lubyRackoff4Cipher.strongPRPRealGame` directly to the multi-key PRF reductions and explicit
  birthday error terms.
* Resource-parametric conditional reduction steps
  (`lubyRackoffCipher_prp_indistinguishableWithin_of_reduction_within`,
  `lubyRackoff4Cipher_strongPRP_indistinguishableWithin_of_reduction_within`) over arbitrary
  `{TargetWithin}` and `{PRFWithin}`.

Scope caveat (`#4088`, `#5285`, `#5293`): the two `…_of_reduction_within` theorems are conditional
algebraic reduction steps—not the cited [BonehShoup2023] Theorem 4.9 / [LubyRackoff1988]
endpoints—and carry no encoded TM/Word-RAM running-time or `#5285` description-size certificate.
Instantiating `{TargetWithin}`/`{PRFWithin}` with unbounded-description computational classes
(`IsOraclePPT`, `Game.WithinOracleTime`, `Game.WithinTimeAndQueries`) collapses computational
security under pointwise `Game.IndistinguishableWithin`. For asymptotic `PRP` and `StrongPRP`
against uniform `IsOraclePPT` distinguishers, see
`CslibFrontier/Crypto/Computational/LubyRackoff.lean`.

## Main results

* `Cslib.Crypto.isQueryBounded_feistelRoundQuery`,
  `Cslib.Crypto.isQueryBounded_feistelInvRoundQuery`,
  `Cslib.Crypto.isQueryBounded_feistelNetworkQuery`,
  `Cslib.Crypto.isQueryBounded_feistelNetworkInvQuery`,
  `Cslib.Crypto.isQueryBounded_lubyRackoffAdversary`,
  `Cslib.Crypto.isQueryBounded_strongLubyRackoffAdversary`,
  `Cslib.Crypto.isQueryBounded_liftForwardDistinguisher`: exact structural query-preservation
  and blowup bounds for Feistel/Luby–Rackoff reductions.
* `Cslib.Crypto.advantage_lubyRackoffCipher_le`,
  `Cslib.Crypto.advantage_lubyRackoff4Cipher_strongPRP_le`: finite-level keyed concrete hybrid
  bounds for `lubyRackoffCipher` and `lubyRackoff4Cipher`.
* `Cslib.Crypto.lubyRackoffCipher_prp_indistinguishableWithin_of_reduction_within`,
  `Cslib.Crypto.lubyRackoff4Cipher_strongPRP_indistinguishableWithin_of_reduction_within`:
  resource-parametric conditional reduction steps for three- and four-round Luby–Rackoff ciphers.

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

/-! ### Exact query-blowup certificates for Feistel and Luby–Rackoff reductions -/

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

/-- The three-round Luby–Rackoff adapter `lubyRackoffAdversary` multiplies the query count by at
most `3` (`3 * q` PRF queries for a `q`-query PRP adversary). -/
theorem isQueryBounded_lubyRackoffAdversary {adversary : OracleDistinguisher} {n q : ℕ}
    (hq : (adversary n []).IsQueryBounded q) :
    (lubyRackoffAdversary adversary n []).IsQueryBounded (3 * q) := by
  rw [lubyRackoffAdversary, Nat.mul_comm, ← OracleComp.substitute_eq_interpret,
    ← ProbOracleComp.simulate]
  refine ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0) (cost := fun _ => 3)
    (fun req => ?_) (hq.mul_of_le (c := 3) fun req => by cases req <;> simp)
  dsimp only [lubyRackoffQuery]
  split_ifs
  · exact isQueryBounded_feistelNetworkQuery [0, 1, 2] n req.2
  · exact OracleComp.IsCostBounded.pure [] 3

/-- The four-round bidirectional Luby–Rackoff adapter `strongLubyRackoffAdversary` multiplies the
query count by at most `4`. -/
theorem isQueryBounded_strongLubyRackoffAdversary {adversary : StrongPRPDistinguisher} {n q : ℕ}
    (hq : (adversary n []).IsQueryBounded q) :
    (strongLubyRackoffAdversary adversary n []).IsQueryBounded (4 * q) := by
  rw [strongLubyRackoffAdversary, Nat.mul_comm, ← OracleComp.substitute_eq_interpret,
    ← ProbOracleComp.simulate]
  refine ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0) (cost := fun _ => 4)
    (fun ⟨inv, block⟩ => ?_) (hq.mul_of_le (c := 4) fun req => by cases req <;> simp)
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

/-! ### Finite hybrid inequalities and conditional reduction steps -/

private theorem advantage_lubyRackoff_triangle {TargetAdv : Type*}
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (k : ℕ) (wrap : TargetAdv → MultiKeyDistinguisher k)
    (realGame idealGame : TargetAdv → ℕ → ProbComp Bool) (adversary : TargetAdv) (n : ℕ)
    {bd : ℝ≥0}
    (hrealEq : ProbComp.eval (realGame adversary n) =
      ProbComp.eval (prfMultiRealGame family k (wrap adversary) n))
    (hideal : Game.advantage (ProbComp.eval (prfMultiIdealGame k (wrap adversary) n))
      (ProbComp.eval (idealGame adversary n)) ≤ bd) :
    Game.advantage (ProbComp.eval (realGame adversary n)) (ProbComp.eval (idealGame adversary n)) ≤
      (∑ j ∈ Finset.range k,
        Game.advantage
          (ProbComp.eval (prfRealGame id family (prfMultiReduction family k j (wrap adversary)) n))
          (ProbComp.eval
            (prfIdealGame id id (prfMultiReduction family k j (wrap adversary)) n))) + bd := by
  have hreal : Game.advantage (ProbComp.eval (realGame adversary n))
      (ProbComp.eval (prfMultiIdealGame k (wrap adversary) n)) ≤
      ∑ j ∈ Finset.range k,
        Game.advantage
          (ProbComp.eval (prfRealGame id family (prfMultiReduction family k j (wrap adversary)) n))
          (ProbComp.eval
            (prfIdealGame id id (prfMultiReduction family k j (wrap adversary)) n)) := by
    rw [hrealEq]
    exact advantage_prfMultiRealGame_prfMultiIdealGame_le hlen (wrap adversary) n
  exact (Game.advantage_triangle _ _ _).trans (add_le_add hreal hideal)

private theorem sum_multiKey_prf_le {TargetAdv PRFResource : Type*}
    {family : List Bool → List Bool → List Bool} {k : ℕ}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin ε_prf)
    (wrap : TargetAdv → MultiKeyDistinguisher k) (n : ℕ)
    (res : Fin k → PRFResource) (adversary : TargetAdv)
    (hwithin : ∀ j : Fin k,
      PRFWithin n (res j) (prfMultiReduction family k j.val (wrap adversary))) :
    (∑ j ∈ Finset.range k,
      Game.advantage
        (ProbComp.eval (prfRealGame id family (prfMultiReduction family k j (wrap adversary)) n))
        (ProbComp.eval
          (prfIdealGame id id (prfMultiReduction family k j (wrap adversary)) n))) ≤
      ∑ j : Fin k, ε_prf n (res j) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    Game.advantage
      (ProbComp.eval (prfRealGame id family (prfMultiReduction family k j (wrap adversary)) n))
      (ProbComp.eval
        (prfIdealGame id id (prfMultiReduction family k j (wrap adversary)) n))) k]
  exact Finset.sum_le_sum fun j _ => hprf n (res j) _ (hwithin j)

/-- **Finite concrete three-round Luby–Rackoff PRP advantage bound**: for any length-preserving,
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
  refine advantage_lubyRackoff_triangle hlen 3 lubyRackoffAdversary
    (lubyRackoffCipher family hpoly hlen).prpRealGame (prpIdealGame (fun n => 2 * n))
    adversary n (eval_prpRealGame_lubyRackoffCipher hpoly hlen adversary n) ?_
  simpa only [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
    NNReal.coe_natCast, NNReal.coe_inv, NNReal.coe_pow] using
    advantage_lubyRackoffRandomRounds_prpIdealGame_le adversary n q hq

/-- **Finite concrete four-round Luby–Rackoff strong-PRP advantage bound**: for any
length-preserving, polynomial-time `family`, security level `n`, and `q`-query bidirectional
adversary, the strong-PRP advantage of `lubyRackoff4Cipher` is at most the sum of the four hybrid
PRF advantages plus `2 * q.choose 2 / 2^n + 2 * q.choose 2 / 4^n`. Each hybrid reduction makes at
most `4 * q` queries. -/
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
  refine advantage_lubyRackoff_triangle hlen 4 strongLubyRackoffAdversary
    (lubyRackoff4Cipher family hpoly hlen).strongPRPRealGame (strongPRPIdealGame (fun n => 2 * n))
    adversary n (eval_strongPRPRealGame_lubyRackoff4Cipher hpoly hlen adversary n) ?_
  simpa only [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
    NNReal.coe_natCast, NNReal.coe_inv, NNReal.coe_pow] using
    advantage_lubyRackoff4RandomRounds_strongPRPIdealGame_le adversary n q hq

/-- Conditional algebraic reduction step—not the cited [BonehShoup2023] Theorem 4.9 /
[LubyRackoff1988] endpoint—parameterized by `hwithin` over `{TargetWithin}` and `{PRFWithin}`
for the three-round Luby–Rackoff cipher `lubyRackoffCipher`, with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`). Instantiating
`{TargetWithin}`/`{PRFWithin}` with unbounded-description computational classes (`IsOraclePPT`,
`Game.WithinOracleTime`, `Game.WithinTimeAndQueries`) collapses computational security under
pointwise `Game.IndistinguishableWithin`. -/
theorem lubyRackoffCipher_prp_indistinguishableWithin_of_reduction_within
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin ε_prf)
    (mapRes : ℕ → TargetResource → Fin 3 → PRFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r adversary, TargetWithin n r adversary → (adversary n []).IsQueryBounded (q n r))
    (hwithin : ∀ n r adversary, TargetWithin n r adversary → ∀ j : Fin 3,
      PRFWithin n (mapRes n r j)
        (prfMultiReduction family 3 j.val (lubyRackoffAdversary adversary))) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval ((lubyRackoffCipher family hpoly hlen).prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame (fun n => 2 * n) adversary n))
      TargetWithin
      (fun n r => (∑ j : Fin 3, ε_prf n (mapRes n r j)) +
        (2 * ((q n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          ((q n r).choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2)) := fun n r adversary hw =>
  (advantage_lubyRackoffCipher_le hpoly hlen adversary (hq n r adversary hw)).trans
    (add_le_add (sum_multiKey_prf_le hprf lubyRackoffAdversary n (mapRes n r) adversary
      (hwithin n r adversary hw)) le_rfl)

/-- Conditional algebraic reduction step—not the cited [BonehShoup2023] Theorem 4.9 /
[LubyRackoff1988] endpoint—parameterized by `hwithin` over `{TargetWithin}` and `{PRFWithin}`
for the four-round strong Luby–Rackoff cipher `lubyRackoff4Cipher`, with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`). Instantiating
`{TargetWithin}`/`{PRFWithin}` with unbounded-description computational classes (`IsOraclePPT`,
`Game.WithinOracleTime`, `Game.WithinTimeAndQueries`) collapses computational security under
pointwise `Game.IndistinguishableWithin`. -/
theorem lubyRackoff4Cipher_strongPRP_indistinguishableWithin_of_reduction_within
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → StrongPRPDistinguisher → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin ε_prf)
    (mapRes : ℕ → TargetResource → Fin 4 → PRFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r adversary, TargetWithin n r adversary → (adversary n []).IsQueryBounded (q n r))
    (hwithin : ∀ n r adversary, TargetWithin n r adversary → ∀ j : Fin 4,
      PRFWithin n (mapRes n r j)
        (prfMultiReduction family 4 j.val (strongLubyRackoffAdversary adversary))) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval ((lubyRackoff4Cipher family hpoly hlen).strongPRPRealGame adversary n))
      (fun adversary n => ProbComp.eval (strongPRPIdealGame (fun n => 2 * n) adversary n))
      TargetWithin
      (fun n r => (∑ j : Fin 4, ε_prf n (mapRes n r j)) +
        (2 * ((q n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          2 * ((q n r).choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2)) := fun n r adversary hw =>
  (advantage_lubyRackoff4Cipher_strongPRP_le hpoly hlen adversary (hq n r adversary hw)).trans
    (add_le_add (sum_multiKey_prf_le hprf strongLubyRackoffAdversary n (mapRes n r) adversary
      (hwithin n r adversary hw)) le_rfl)

end Cslib.Crypto
