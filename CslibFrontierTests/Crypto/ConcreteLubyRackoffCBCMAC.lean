/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.CBCMAC.Concrete
import CslibFrontier.Crypto.Computational.CMAC.Concrete
import CslibFrontier.Crypto.Computational.LubyRackoff.Concrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Languages.Probabilistic.Sum.Lift
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Tactic.PolyTime

/-!
# Checked Tests for Concrete Luby–Rackoff, CBC-MAC, and CMAC Security

Exercises concrete finite-resource declarations in `LubyRackoff`, `CBCMAC`, `LubyRackoff.Concrete`,
`CBCMAC.Concrete`, and `CMAC.Concrete`:

* Non-zero query-blowup certificates on `LubyRackoff` (`isQueryBounded_lubyRackoffAdversary`,
  `isQueryBounded_strongLubyRackoffAdversary`, arbitrary `{aux}`) and `CBCMAC`
  (`isQueryBounded_cbcMacQueries`, `isQueryBounded_cbcMacToPrfDistinguisher`,
  `isQueryBounded_lengthPrependedToPrfDistinguisher`,
  `isQueryBounded_restrictLengthDistinguisher` with arbitrary `{aux}`,
  `isQueryBounded_cbcFixedBlockMacToPrfDistinguisher`).
* Strictly `< 1` concrete `128`-bit regime evaluations (`≤ 1 / 2 ^ 60`) for Luby–Rackoff and
  CBC-MAC bounds over abstract `{PRFWithin}` premises, plus an unconditional `≤ 1 / 2 ^ 128` CMAC
  bound (`q = 1`, `ℓ := fun _ => 0`) instantiated directly on `xorFamily`.
* Boundary checks for `0 < n → 0 < ℓ n` with `ℓ 0 = 0` (`advantage_cbcMac_fixedBlock_le`,
  `cbcMac_fixedBlock_indistinguishableWithin_of_reduction_within`,
  `cbcFixedBlockMAC_sufCma_succWithin_of_reduction_within`) and for `¬ L n < 2 ^ n` at `q = 0`
  (`lengthPrependedCbcMac_indistinguishableWithin_of_reduction_within`).
* Concrete `1`-query length-extension non-vacuity separation (`cbcExtensionForger`,
  `eval_macSufCmaGameOn_cbcMacFamily_cbcExtensionForger`, `not_succWithin_cbcMacFamily_queries` at
  `q = 2 ≥ 1`, `not_succWithin_cbcMacFamily_of_within`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteLubyRackoffCBCMAC

open Cslib Cslib.Crypto Cslib.Crypto.PRF Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Fixtures and non-zero query-blowup checks (arbitrary `aux`) -/

private def xorFamily (key query : List Bool) : List Bool := List.zipWith Bool.xor key query

private theorem length_xorFamily (key query : List Bool) (h : query.length = key.length) :
    (xorFamily key query).length = key.length := by
  simp [xorFamily, h]

private def twoZeroBlockDistinguisher : OracleDistinguisher := fun n _ => do
  let r₁ ← List.take n <$> ProbOracleComp.query ((), List.replicate n false)
  let _r₂ ← List.take n <$> ProbOracleComp.query ((), List.replicate n true)
  pure (r₁.headD false)

private def twoZeroStrongDistinguisher : StrongPRPDistinguisher := fun n _ => do
  let r₁ ← ProbOracleComp.query (false, List.replicate (2 * n) false)
  let _r₂ ← ProbOracleComp.query (true, List.replicate (2 * n) true)
  pure (r₁.headD false)

private def oneZeroBlockDistinguisher : OracleDistinguisher := fun n _ =>
  (fun reply => reply.headD false) <$>
    (List.take n <$> ProbOracleComp.query ((), List.replicate n false))

private def oneQueryForger : Forger := fun n _ => do
  let tag ← ProbOracleComp.query ((), List.replicate (4 * n) false)
  pure (List.replicate (4 * n) true, tag)

private theorem twoZeroBlockDistinguisher_bounded (n : ℕ) (aux : List Bool) :
    (twoZeroBlockDistinguisher n aux).IsQueryBounded 2 := by
  unfold twoZeroBlockDistinguisher
  rw [show (2 : ℕ) = 1 + 1 from rfl]
  refine OracleComp.IsCostBounded.bind ?_ fun _ => ?_
  · simp only [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _
  · rw [show (1 : ℕ) = 1 + 0 from rfl]
    refine OracleComp.IsCostBounded.bind ?_ fun _ => OracleComp.IsCostBounded.pure _ 0
    simp only [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _

private theorem twoZeroStrongDistinguisher_bounded (n : ℕ) (aux : List Bool) :
    (twoZeroStrongDistinguisher n aux).IsQueryBounded 2 := by
  unfold twoZeroStrongDistinguisher
  rw [show (2 : ℕ) = 1 + 1 from rfl]
  refine (ProbOracleComp.IsQueryBounded.query _).bind fun _ => ?_
  rw [show (1 : ℕ) = 1 + 0 from rfl]
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem oneZeroBlockDistinguisher_bounded (n : ℕ) :
    (oneZeroBlockDistinguisher n []).IsQueryBounded 1 := by
  unfold oneZeroBlockDistinguisher
  simp only [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

private theorem oneQueryForger_bounded (n : ℕ) :
    (oneQueryForger n []).IsQueryBounded 1 := by
  unfold oneQueryForger
  rw [show (1 : ℕ) = 1 + 0 from rfl]
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem isOraclePPT_oneZeroBlockDistinguisher :
    IsOraclePPT encBool oneZeroBlockDistinguisher := by
  let EIn := encProd encUnary encBits
  have hq1 : IsOraclePPTOn EIn encBits
      (fun p : ℕ × List Bool =>
        List.take p.1 <$> ProbOracleComp.query ((), List.replicate p.1 false)) := by
    refine IsOraclePPTOn.query_take () ?_ ?_
    · dsimp only [EIn]
      polytime
    · dsimp only [EIn]
      fun_prop
  exact (hq1.map (by polytime)).isOraclePPT

private theorem oneQuery_blowup (n : ℕ) :
    (lubyRackoffAdversary twoZeroBlockDistinguisher n [true]).IsQueryBounded 6 ∧
      (strongLubyRackoffAdversary twoZeroStrongDistinguisher n [false, true]).IsQueryBounded 8 ∧
      (cbcMacQueries n (List.replicate (4 * n) false)).IsQueryBounded 4 ∧
      (cbcMacToPrfDistinguisher (fun _ => 4) oneZeroBlockDistinguisher n []).IsQueryBounded 4 ∧
      (lengthPrependedToPrfDistinguisher (fun _ => 8) oneZeroBlockDistinguisher n []).IsQueryBounded
        9 ∧
      (restrictLengthDistinguisher (fun m => 4 * m)
        twoZeroBlockDistinguisher n [true]).IsQueryBounded 2 ∧
      (cbcFixedBlockMacToPrfDistinguisher (fun _ => 4) oneQueryForger n []).IsQueryBounded 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using isQueryBounded_lubyRackoffAdversary (twoZeroBlockDistinguisher_bounded n [true])
  · simpa using isQueryBounded_strongLubyRackoffAdversary
      (twoZeroStrongDistinguisher_bounded n [false, true])
  · have hq := isQueryBounded_cbcMacQueries n (List.replicate (4 * n) false)
    have hdiv : (List.replicate (4 * n) false).length / n ≤ 4 := by
      rw [List.length_replicate]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [Nat.mul_div_cancel _ hn]
    exact hq.mono hdiv
  · simpa using isQueryBounded_cbcMacToPrfDistinguisher (fun _ => 4) _
      (oneZeroBlockDistinguisher_bounded n)
  · simpa using isQueryBounded_lengthPrependedToPrfDistinguisher (fun _ => 8) _
      (oneZeroBlockDistinguisher_bounded n)
  · exact isQueryBounded_restrictLengthDistinguisher (fun m => 4 * m) _
      (twoZeroBlockDistinguisher_bounded n [true])
  · simpa using isQueryBounded_cbcFixedBlockMacToPrfDistinguisher (fun _ => 4) _
      (oneQueryForger_bounded n)

/-! ### 2. Strictly `< 1` numerical regimes (`128`-bit) -/

private theorem lubyRackoff3_128bit_lt_one
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {PRFWithin : ℕ → ℕ → OracleDistinguisher → Prop}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin (fun _ _ => (1 : ℝ≥0) / 2 ^ 80))
    (adversary : OracleDistinguisher) (hq : (adversary 128 []).IsQueryBounded (2 ^ 30))
    (hwithin : ∀ j : Fin 3,
      PRFWithin 128 (3 * 2 ^ 30)
        (prfMultiReduction family 3 j.val (lubyRackoffAdversary adversary))) :
    Game.advantage
        (ProbComp.eval ((lubyRackoffCipher family hpoly hlen).prpRealGame adversary 128))
        (ProbComp.eval (prpIdealGame (fun m => 2 * m) adversary 128)) ≤
      (1 : ℝ≥0) / 2 ^ 60 := by
  have h := lubyRackoffCipher_prp_indistinguishableWithin_of_reduction_within hpoly hlen
    (TargetWithin := fun n r A =>
      n = 128 ∧ r = 2 ^ 30 ∧ (A 128 []).IsQueryBounded r ∧
        ∀ j : Fin 3, PRFWithin 128 (3 * 2 ^ 30)
          (prfMultiReduction family 3 j.val (lubyRackoffAdversary A)))
    hprf (fun _ r _ => 3 * r) (fun _ r => r) (by rintro n r A ⟨rfl, rfl, hA, _⟩; exact hA)
    (by
      rintro n r A ⟨rfl, rfl, _, hw⟩ j
      exact hw j)
    128 (2 ^ 30) adversary ⟨rfl, rfl, hq, hwithin⟩
  refine h.trans ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num [Nat.choose_two_right]

private theorem lubyRackoff4_strong_128bit_lt_one
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {PRFWithin : ℕ → ℕ → OracleDistinguisher → Prop}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin (fun _ _ => (1 : ℝ≥0) / 2 ^ 80))
    (adversary : StrongPRPDistinguisher) (hq : (adversary 128 []).IsQueryBounded (2 ^ 30))
    (hwithin : ∀ j : Fin 4,
      PRFWithin 128 (4 * 2 ^ 30)
        (prfMultiReduction family 4 j.val (strongLubyRackoffAdversary adversary))) :
    Game.advantage
        (ProbComp.eval ((lubyRackoff4Cipher family hpoly hlen).strongPRPRealGame adversary 128))
        (ProbComp.eval (strongPRPIdealGame (fun m => 2 * m) adversary 128)) ≤
      (1 : ℝ≥0) / 2 ^ 60 := by
  have h := lubyRackoff4Cipher_strongPRP_indistinguishableWithin_of_reduction_within hpoly hlen
    (TargetWithin := fun n r A =>
      n = 128 ∧ r = 2 ^ 30 ∧ (A 128 []).IsQueryBounded r ∧
        ∀ j : Fin 4, PRFWithin 128 (4 * 2 ^ 30)
          (prfMultiReduction family 4 j.val (strongLubyRackoffAdversary A)))
    hprf (fun _ r _ => 4 * r) (fun _ r => r) (by rintro n r A ⟨rfl, rfl, hA, _⟩; exact hA)
    (by
      rintro n r A ⟨rfl, rfl, _, hw⟩ j
      exact hw j)
    128 (2 ^ 30) adversary ⟨rfl, rfl, hq, hwithin⟩
  refine h.trans ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num [Nat.choose_two_right]

private theorem cbcMac_prefixFree_128bit_lt_one
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {PRFWithin : ℕ → ℕ → OracleDistinguisher → Prop}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin (fun _ _ => (1 : ℝ≥0) / 2 ^ 80))
    (adversary : OracleDistinguisher) (hq : (adversary 128 []).IsQueryBounded (2 ^ 30))
    (hpf : IsPrefixFreeOn (nonemptyBlockWordValid id (fun _ => 4) 128) 128 (adversary 128 []))
    (hwithin : PRFWithin 128 (2 ^ 30 * 4) (cbcMacToPrfDistinguisher (fun _ => 4) adversary)) :
    Game.advantage
        (ProbComp.eval
          (prfRealGameOn (nonemptyBlockWordValid id (fun _ => 4)) (cbcMacFamily family)
            adversary 128))
        (ProbComp.eval (prfIdealGameOn (nonemptyBlockWordValid id (fun _ => 4)) id adversary 128)) ≤
      (1 : ℝ≥0) / 2 ^ 60 := by
  have h := cbcMac_prefixFree_indistinguishableWithin_of_reduction_within hlen (fun _ => 4)
    (TargetWithin := fun n r A =>
      n = 128 ∧ r = 2 ^ 30 ∧ (A 128 []).IsQueryBounded r ∧
        IsPrefixFreeOn (nonemptyBlockWordValid id (fun _ => 4) 128) 128 (A 128 []) ∧
        PRFWithin 128 (2 ^ 30 * 4) (cbcMacToPrfDistinguisher (fun _ => 4) A))
    hprf (fun _ r => r * 4) (fun _ r => r) (by rintro n r A ⟨rfl, rfl, hA, _, _⟩; exact hA)
    (by rintro n r A ⟨rfl, rfl, _, hpfA, _⟩; exact hpfA)
    (by rintro n r A ⟨rfl, rfl, _, _, hw⟩; exact hw)
    128 (2 ^ 30) adversary ⟨rfl, rfl, hq, hpf, hwithin⟩
  refine h.trans ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

private def fourBlocks (_ : ℕ) : ℕ := 4

private theorem cbcMac_fixedBlock_128bit_lt_one
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {PRFWithin : ℕ → ℕ → OracleDistinguisher → Prop}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin (fun _ _ => (1 : ℝ≥0) / 2 ^ 80))
    (adversary : OracleDistinguisher) (hq : (adversary 128 []).IsQueryBounded (2 ^ 30))
    (hwithin : PRFWithin 128 (2 ^ 30 * 4)
      (cbcMacToPrfDistinguisher fourBlocks
        (restrictLengthDistinguisher (fun m => fourBlocks m * m) adversary))) :
    Game.advantage
        (ProbComp.eval
          (prfRealGame (fun m => fourBlocks m * m) (cbcMacFamily family) adversary 128))
        (ProbComp.eval (prfIdealGame (fun m => fourBlocks m * m) id adversary 128)) ≤
      (1 : ℝ≥0) / 2 ^ 60 := by
  have h := cbcMac_fixedBlock_indistinguishableWithin_of_reduction_within hlen fourBlocks
    (fun _ _ => by dsimp [fourBlocks]; decide)
    (TargetWithin := fun n r A =>
      n = 128 ∧ r = 2 ^ 30 ∧ (A 128 []).IsQueryBounded r ∧
        PRFWithin 128 (2 ^ 30 * 4)
          (cbcMacToPrfDistinguisher fourBlocks
            (restrictLengthDistinguisher (fun m => fourBlocks m * m) A)))
    hprf (fun _ r => r * 4) (fun _ r => r) (by rintro n r A ⟨rfl, rfl, hA, _⟩; exact hA)
    (by
      rintro n r A ⟨rfl, rfl, _, hw⟩
      simpa only [fourBlocks] using hw)
    128 (2 ^ 30) adversary ⟨rfl, rfl, hq, hwithin⟩
  refine h.trans ?_
  dsimp only [fourBlocks]
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

private theorem lengthPrependedCbcMac_128bit_lt_one
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {PRFWithin : ℕ → ℕ → OracleDistinguisher → Prop}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin (fun _ _ => (1 : ℝ≥0) / 2 ^ 80))
    (adversary : OracleDistinguisher) (hq : (adversary 128 []).IsQueryBounded (2 ^ 30))
    (hwithin : PRFWithin 128 (9 * 2 ^ 30)
      (lengthPrependedToPrfDistinguisher (fun _ => 8) adversary)) :
    Game.advantage
        (ProbComp.eval
          (prfRealGameOn (boundedBlockWordValid id (fun _ => 8))
            (lengthPrependedCbcMacFamily family)
            adversary 128))
        (ProbComp.eval (prfIdealGameOn (boundedBlockWordValid id (fun _ => 8)) id adversary 128)) ≤
      (1 : ℝ≥0) / 2 ^ 60 := by
  have h := lengthPrependedCbcMac_indistinguishableWithin_of_reduction_within hlen (fun _ => 8)
    (TargetWithin := fun n r A =>
      n = 128 ∧ r = 2 ^ 30 ∧ (A 128 []).IsQueryBounded r ∧
        PRFWithin 128 (9 * 2 ^ 30) (lengthPrependedToPrfDistinguisher (fun _ => 8) A))
    hprf (fun _ r => 9 * r) (fun _ r => r) (by rintro n r A ⟨rfl, rfl, hA, _⟩; exact hA)
    (by rintro n r A ⟨rfl, rfl, _, hw⟩; exact hw)
    128 (2 ^ 30) adversary ⟨rfl, rfl, hq, hwithin⟩
  refine h.trans ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

private theorem cbcFixedBlockMAC_sufCma_128bit_lt_one
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {PRFWithin : ℕ → ℕ → OracleDistinguisher → Prop}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin (fun _ _ => (1 : ℝ≥0) / 2 ^ 80))
    (forger : Forger) (hfq : (forger 128 []).IsQueryBounded (2 ^ 30))
    (hwithin : PRFWithin 128 ((2 ^ 30 + 1) * 4)
      (cbcFixedBlockMacToPrfDistinguisher (fun _ => 4) forger)) :
    Game.succProbability
        (ProbComp.eval
          ((cbcFixedBlockMAC (fun _ => 4) (ComputableInPolyTime.const 4) family
            hpoly).sufCmaGame forger 128)) ≤
      (1 : ℝ≥0) / 2 ^ 60 := by
  have h := cbcFixedBlockMAC_sufCma_succWithin_of_reduction_within (fun _ => 4)
    (ComputableInPolyTime.const 4) (fun _ _ => by decide) hpoly hlen
    (TargetWithin := fun n r F =>
      n = 128 ∧ r = 2 ^ 30 ∧ (F 128 []).IsQueryBounded r ∧
        PRFWithin 128 ((2 ^ 30 + 1) * 4) (cbcFixedBlockMacToPrfDistinguisher (fun _ => 4) F))
    hprf (fun _ r => (r + 1) * 4) (fun _ r => r) (by rintro n r F ⟨rfl, rfl, hF, _⟩; exact hF)
    (by rintro n r F ⟨rfl, rfl, _, hw⟩; exact hw)
    128 (2 ^ 30) forger ⟨rfl, rfl, hfq, hwithin⟩
  refine h.trans ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

private def oneEmptyWordDistinguisher : OracleDistinguisher := fun n _ =>
  (fun reply => reply.headD false) <$> (List.take n <$> ProbOracleComp.query ((), []))

private theorem oneEmptyWordDistinguisher_bounded (n : ℕ) :
    (oneEmptyWordDistinguisher n []).IsQueryBounded 1 := by
  unfold oneEmptyWordDistinguisher
  simp only [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

private theorem isOraclePPT_oneEmptyWordDistinguisher :
    IsOraclePPT encBool oneEmptyWordDistinguisher := by
  let EIn := encProd encUnary encBits
  have hq1 : IsOraclePPTOn EIn encBits
      (fun p : ℕ × List Bool => List.take p.1 <$> ProbOracleComp.query ((), [])) := by
    refine IsOraclePPTOn.query_take () ?_ ?_
    · dsimp only [EIn]
      polytime
    · dsimp only [EIn]
      fun_prop
  exact (hq1.map (by polytime)).isOraclePPT

private theorem eval_run_zeroQuery_eq {α : Type} {P : WordOracleComp Unit α}
    (hQ : P.IsQueryBounded 0) (o : Unit × List Bool → ProbComp (List Bool)) :
    ProbComp.eval (P.run o) = ProbComp.eval (P.run fun _ => pure []) := by
  have hnone : P.QueriesSatisfy (fun _ => False) :=
    hQ.of_le fun q => by rcases q with _ | _ <;> simp
  exact hnone.eval_run_congr fun _ h => h.elim

private theorem eval_lazyRun_zeroQuery_eq {σ α : Type}
    {handler : Unit × List Bool → StateT σ PMF (List Bool)}
    {P : WordOracleComp Unit α} (hQ : P.IsQueryBounded 0) (s : σ) :
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k)) handler)
      P).run s).map Prod.fst =
      ProbComp.eval (P.run fun _ => pure []) := by
  have hnone : P.QueriesSatisfy (fun _ => False) :=
    hQ.of_le fun q => by rcases q with _ | _ <;> simp
  have hinterp :
      OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k)) handler) P =
        OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
            (fun _ t => (fun a => (a, t)) <$> PMF.pure [])) P := by
    refine OracleComp.QueriesSatisfy.interpret_congr hnone fun q hq => ?_
    rcases q with k | req
    · rfl
    · exact hq.elim
  rw [hinterp, OracleComp.run_interpret_sumHandler_readOnly]
  change PMF.map Prod.fst (PMF.map (fun a => (a, s)) _) = _
  rw [PMF.map_comp]
  have hid : Prod.fst ∘ (fun a : α => (a, s)) = id := rfl
  rw [hid, PMF.map_id, ProbOracleComp.eval_run]
  simp only [ProbComp.eval_pure]

private theorem eval_run_xor_eq_lazy {n : ℕ} {α : Type} (P : WordOracleComp Unit α)
    (hQ : P.IsQueryBounded 1) :
    (BitString.uniformList n).bind (fun key =>
      ProbComp.eval (P.run fun request => pure (prfOracle xorFamily n key request.2))) =
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (fun request => lazyRandomFunctionOracle n n request.2))
        P).run (fun _ => none)).map Prod.fst := by
  classical
  induction P with
  | pure a =>
    simp [PMF.bind_const]
  | liftBind q cont ih =>
    rcases q with k | ⟨⟨⟩, query⟩
    · let cont' : Fin (k + 1) → WordOracleComp Unit α := cont
      have hcont : ∀ c, (cont' c).IsQueryBounded 1 := by
        simpa [cont', Sum.elim] using (OracleComp.IsCostBounded.liftBind_iff.mp hQ).2
      change (BitString.uniformList n).bind (fun key =>
          ProbComp.eval
            ((OracleComp.query (Sum.inl k) >>= cont' : WordOracleComp Unit α).run
              fun request => pure (prfOracle xorFamily n key request.2))) =
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
            (fun request => lazyRandomFunctionOracle n n request.2))
          (OracleComp.query (Sum.inl k) >>= cont' : WordOracleComp Unit α)).run
            (fun _ => none)).map Prod.fst
      simp only [ProbOracleComp.eval_run, OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.sumHandler, StateT.run_bind, StateT.run_lift, PMF.map_bind,
        Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure, PMF.bind_bind,
        PMF.pure_bind]
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext fun c => by
        simpa only [ProbOracleComp.eval_run] using ih c (hcont c))
    · let cont' : List Bool → WordOracleComp Unit α := cont
      have hcont : ∀ reply, (cont' reply).IsQueryBounded 0 := by
        have h := OracleComp.IsCostBounded.liftBind_iff.mp hQ
        simpa [cont', Sum.elim] using h.2
      change (BitString.uniformList n).bind (fun key =>
          ProbComp.eval
            ((OracleComp.query (Sum.inr (Unit.unit, query)) >>= cont' : WordOracleComp Unit α).run
              fun request => pure (prfOracle xorFamily n key request.2))) =
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
            (fun request => lazyRandomFunctionOracle n n request.2))
          (OracleComp.query (Sum.inr (Unit.unit, query)) >>= cont' : WordOracleComp Unit α)).run
            (fun _ => none)).map Prod.fst
      have hlhs :
          (BitString.uniformList n).bind (fun key =>
            ProbComp.eval
              ((OracleComp.query (Sum.inr (Unit.unit, query)) >>= cont' : WordOracleComp Unit α).run
                fun request => pure (prfOracle xorFamily n key request.2))) =
            ((BitString.uniformList n).map (fun key => prfOracle xorFamily n key query)).bind
              fun reply => ProbComp.eval ((cont' reply).run fun _ => pure []) := by
        simp only [ProbOracleComp.eval_run, OracleComp.interpret_bind, OracleComp.interpret_query,
          OracleComp.sumHandler, ProbComp.eval_pure,
          Probability.PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.map, PMF.bind_bind,
          Function.comp_def]
        refine congrArg (PMF.bind _) (funext fun key => ?_)
        simpa only [ProbOracleComp.eval_run, ProbComp.eval_pure] using
          eval_run_zeroQuery_eq (hcont (prfOracle xorFamily n key query))
            (fun request => pure (prfOracle xorFamily n key request.2))
      have hrhs :
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
              (fun request => lazyRandomFunctionOracle n n request.2))
            (OracleComp.query (Sum.inr (Unit.unit, query)) >>= cont' :
              WordOracleComp Unit α)).run (fun _ => none)).map Prod.fst =
            (((lazyRandomFunctionOracle n n query).run (fun _ => none)).map Prod.fst).bind
              fun reply => ProbComp.eval ((cont' reply).run fun _ => pure []) := by
        rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
        dsimp only [OracleComp.sumHandler]
        rw [Probability.PMF.monad_bind_eq_bind, PMF.map_bind, PMF.map, PMF.bind_bind]
        simp only [Function.comp_def, PMF.pure_bind]
        refine congrArg (PMF.bind _) (funext fun rs => eval_lazyRun_zeroQuery_eq (hcont rs.1) rs.2)
      rw [hlhs, hrhs]
      refine congrArg (PMF.bind · _) ?_
      by_cases hlen : query.length = n
      · have hleft :
            (BitString.uniformList n).map (fun key => prfOracle xorFamily n key query) =
              BitString.uniformList n := by
          have hfun : (fun key => prfOracle xorFamily n key query) =
              fun key => List.zipWith Bool.xor key query := by
            funext key
            simp [prfOracle, xorFamily, hlen]
          rw [hfun]
          simpa [hlen] using BitString.uniformList_map_zipWith_xor query
        have hright :
            ((lazyRandomFunctionOracle n n query).run (fun _ => none)).map Prod.fst =
              BitString.uniformList n := by
          simp only [lazyRandomFunctionOracle, randomFunctionQuery, ite_eq_left hlen,
            OracleComp.interpret_map, StateT.run_map, BitString.uniformList]
          rw [show (ProbOracleComp.query (BitString.ofList n query) :
              ProbOracleComp (fun _ : BitString n => BitString n) (BitString n)) =
              OracleComp.query (Sum.inr (BitString.ofList n query)) from rfl,
            OracleComp.interpret_query]
          dsimp only [OracleComp.sumHandler, Sum.elim_inr]
          change PMF.map Prod.fst (PMF.map (fun p => (List.ofFn p.1, p.2))
              (RandomOracle.answer (fun _ => PMF.uniformOfFintype (BitString n))
                (BitString.ofList n query) (fun _ => none))) = _
          rw [RandomOracle.answer_of_none _ _ _ rfl]
          simp [PMF.map_comp, Function.comp_def]
        rw [hleft, hright]
      · have hleft :
            (BitString.uniformList n).map (fun key => prfOracle xorFamily n key query) =
              PMF.pure [] := by
          simp [prfOracle, hlen, PMF.map, Function.comp_def, PMF.bind_const]
        have hright :
            ((lazyRandomFunctionOracle n n query).run (fun _ => none)).map Prod.fst =
              PMF.pure [] := by
          simp [lazyRandomFunctionOracle, randomFunctionQuery, hlen]
        rw [hleft, hright]

private theorem advantage_prfRealGame_xorFamily_eq_zero {n : ℕ} (B : OracleDistinguisher)
    (hQ : (B n []).IsQueryBounded 1) :
    Game.advantage (ProbComp.eval (prfRealGame id xorFamily B n))
      (ProbComp.eval (prfIdealGame id id B n)) = 0 := by
  have hreal :
      ProbComp.eval (prfRealGame id xorFamily B n) =
        ProbComp.eval (prfIdealGame id id B n) := by
    rw [prfRealGame, ProbComp.eval_bind, BitString.eval_sampleList, prfIdealGame_eq_lazy]
    exact eval_run_xor_eq_lazy (B n []) hQ
  rw [hreal, Game.advantage_self]

private theorem cmac_128bit_lt_one :
    Game.advantage
        (ProbComp.eval (randomizedPrecompositionRealGame
          (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id (fun _ => 0))
          cmacRpfWord (cbcMacFamily xorFamily) oneEmptyWordDistinguisher 128))
        (ProbComp.eval (prfIdealGameOn (boundedBitWordValid id (fun _ => 0)) id
          oneEmptyWordDistinguisher 128)) ≤
      (1 : ℝ≥0) / 2 ^ 128 := by
  obtain ⟨B, C, _hB, _hC, hbound⟩ := exists_prfReductions_cmacIndependentMasks length_xorFamily
    (ComputableInPolyTime.const 0) isOraclePPT_oneEmptyWordDistinguisher
  obtain ⟨hBq, hCq, hadv⟩ := hbound 128 1 (oneEmptyWordDistinguisher_bounded 128)
  have hB0 :
      Game.advantage (ProbComp.eval (prfRealGame id xorFamily B 128))
        (ProbComp.eval (prfIdealGame id id B 128)) = 0 :=
    advantage_prfRealGame_xorFamily_eq_zero B (by simpa using hBq)
  have hC0 :
      Game.advantage (ProbComp.eval (prfRealGame id xorFamily C 128))
        (ProbComp.eval (prfIdealGame id id C 128)) = 0 :=
    advantage_prfRealGame_xorFamily_eq_zero C (by simpa using hCq)
  refine hadv.trans ?_
  rw [hB0, hC0]
  norm_num [Nat.choose_two_right]

/-! ### 3. Zero-level and threshold boundary checks (`CBCMAC.Concrete`) -/

private theorem cbcmac_zeroLevel_zeroCap_check
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries (fun n _ => if n = 0 then (0 : ℝ≥0) else 1)) :
    (Game.advantage
        (ProbComp.eval (prfRealGame (fun m => 0 * m) (cbcMacFamily family)
          oneZeroBlockDistinguisher 0))
        (ProbComp.eval (prfIdealGame (fun m => 0 * m) id oneZeroBlockDistinguisher 0)) = 0) ∧
    (Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (prfRealGame (fun m => (if m = 0 then 0 else 4) * m)
          (cbcMacFamily family) adversary n))
      (fun adversary n =>
        ProbComp.eval (prfIdealGame (fun m => (if m = 0 then 0 else 4) * m) id adversary n))
      Game.WithinQueries
      (fun n q => (if n = 0 then (0 : ℝ≥0) else 1) +
        (q : ℝ≥0) ^ 2 * ((if n = 0 then 0 else 4 : ℕ) : ℝ≥0) ^ 2 / (2 * 2 ^ n))) ∧
    (Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval ((cbcFixedBlockMAC (fun m => if m = 0 then 0 else 4)
          (by polytime) family hpoly).sufCmaGame adversary n))
      Game.WithinQueries
      (fun n q => (if n = 0 then (0 : ℝ≥0) else 1) +
        ((q : ℝ≥0) + 1) ^ 2 * ((if n = 0 then 0 else 4 : ℕ) : ℝ≥0) ^ 2 / (2 * 2 ^ n) +
          (1 : ℝ≥0) / 2 ^ n)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := advantage_cbcMac_fixedBlock_le hlen (fun _ => 0) oneZeroBlockDistinguisher
      (fun hn => (Nat.ne_of_gt hn rfl).elim) (oneZeroBlockDistinguisher_bounded 0)
    have h0 := hprf 0 0 _ (isQueryBounded_cbcMacToPrfDistinguisher (fun _ => 0) _
      (isQueryBounded_restrictLengthDistinguisher (fun m => 0 * m) oneZeroBlockDistinguisher
        (oneZeroBlockDistinguisher_bounded 0)))
    simp only [↓reduceIte, nonpos_iff_eq_zero] at h0
    have hz : ((1 : ℕ) : ℝ≥0) ^ 2 * ((0 : ℕ) : ℝ≥0) ^ 2 / (2 * 2 ^ 0) = 0 := by norm_num
    rw [h0, hz, add_zero] at h
    simpa only [zero_mul] using nonpos_iff_eq_zero.mp h
  · refine cbcMac_fixedBlock_indistinguishableWithin_of_reduction_within hlen
      (fun m => if m = 0 then 0 else 4) (fun _ hn => by simp [hn.ne']) hprf
      (fun _ r => r * 4) (fun _ r => r) (fun _ _ _ h => h) ?_
    intro n r A hA
    exact (isQueryBounded_cbcMacToPrfDistinguisher (fun m => if m = 0 then 0 else 4) _
      (isQueryBounded_restrictLengthDistinguisher _ A hA)).mono
      (Nat.mul_le_mul_left _ (by split_ifs <;> omega))
  · refine cbcFixedBlockMAC_sufCma_succWithin_of_reduction_within
      (fun m => if m = 0 then 0 else 4) (by polytime) (fun _ hn => by simp [hn.ne'])
      hpoly hlen hprf (fun _ r => (r + 1) * 4) (fun _ r => r) (fun _ _ _ h => h) ?_
    intro n r F hF
    exact (isQueryBounded_cbcFixedBlockMacToPrfDistinguisher _ F hF).mono
      (Nat.mul_le_mul_left _ (by split_ifs <;> omega))

private theorem lengthPrependedCbcMac_threshold_zeroQuery
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (fun n q B => n = 4 ∧ q = 0 ∧ (B 4 []).IsQueryBounded 0)
      (fun _ _ => (1 : ℝ≥0) / 4))
    (adversary : OracleDistinguisher) (hq : (adversary 4 []).IsQueryBounded 0) :
    Game.advantage
        (ProbComp.eval
          (prfRealGameOn (boundedBlockWordValid id (fun _ => 16))
            (lengthPrependedCbcMacFamily family)
            adversary 4))
        (ProbComp.eval (prfIdealGameOn (boundedBlockWordValid id (fun _ => 16)) id adversary 4)) ≤
      (1 : ℝ≥0) / 4 := by
  have h := lengthPrependedCbcMac_indistinguishableWithin_of_reduction_within hlen (fun _ => 16)
    (TargetWithin := fun n q A => n = 4 ∧ q = 0 ∧ (A 4 []).IsQueryBounded 0)
    hprf (fun _ r => r) (fun _ r => r) (by rintro n r A ⟨rfl, rfl, hA⟩; exact hA)
    (by
      rintro n r A ⟨rfl, rfl, hA⟩
      exact ⟨rfl, rfl, by
        simpa using isQueryBounded_lengthPrependedToPrfDistinguisher (fun _ => 16) A hA⟩)
    4 0 adversary ⟨rfl, rfl, hq⟩
  simpa only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, zero_div, add_zero] using h

/-! ### 4. Concrete `1`-query non-vacuity separation (`cbcExtensionForger`) -/

private theorem extensionForger_wins_xorCbcMac_128bit :
    (cbcExtensionForger 128 []).IsQueryBounded 1 ∧
      Game.succProbability
          (ProbComp.eval
            (macSufCmaGameOn (boundedBlockWordValid id (fun _ => 2)) (cbcMacFamily xorFamily)
              cbcExtensionForger 128)) = 1 :=
  ⟨isQueryBounded_cbcExtensionForger 128, by
    rw [eval_macSufCmaGameOn_cbcMacFamily_cbcExtensionForger length_xorFamily (by decide)]
    simp [Game.succProbability]⟩

private theorem xorCbcMac_not_succWithin_half :
    ¬ Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (boundedBlockWordValid id (fun _ => 2)) (cbcMacFamily xorFamily)
            adversary n))
      Game.WithinQueries (fun _ _ => (1 : ℝ≥0) / 2) :=
  not_succWithin_cbcMacFamily_queries length_xorFamily ⟨128, by decide, 2, by decide, by norm_num⟩

private theorem xorCbcMac_not_succWithin_arbitrary :
    ¬ Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (boundedBlockWordValid id (fun _ => 2)) (cbcMacFamily xorFamily)
            adversary n))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) :=
  not_succWithin_cbcMacFamily_of_within length_xorFamily ⟨1, le_rfl, (), trivial, by norm_num⟩

end CslibFrontierTests.Crypto.ConcreteLubyRackoffCBCMAC
