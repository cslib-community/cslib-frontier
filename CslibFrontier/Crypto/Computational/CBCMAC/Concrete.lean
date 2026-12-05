/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CBCMAC
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete `(t, q, ε)` security for basic and length-prepended CBC-MAC

This module lifts the concrete collision and MAC-forgery bounds of
`CslibFrontier/Crypto/Computational/CBCMAC.lean` and `CslibFrontier/Crypto/Computational/MAC.lean`
into the concrete `Game.IndistinguishableWithin` / `Game.SuccWithin` /
`Game.WithinTimeAndQueries` framework of `CslibFrontier/Crypto/Game/Concrete.lean`, without
modifying existing source files or introducing new hardness assumption predicates.

Because `cbcMacQueries` and the `MACScheme` definitions in
`CslibFrontier/Crypto/Computational/CBCMAC.lean` are opaque across module boundaries, we provide
transparent `@[expose]` word-oracle adapters (`cbcMacQueriesConcrete`, `cbcMacToPrfConcrete`,
`lengthPrependedToPrfConcrete`, `restrictLengthConcrete`) proved equal in distribution to
`CslibFrontier/Crypto/Computational/CBCMAC.lean`'s reductions against every memoryless
PRF/random-function oracle, while carrying explicit structural query-blowup certificates
(`q * ℓ n`, `q * (L n + 1)`).

## Main results

* `Cslib.Crypto.isQueryBounded_cbcMacToPrfConcrete`,
  `Cslib.Crypto.isQueryBounded_lengthPrependedToPrfConcrete`,
  `Cslib.Crypto.isQueryBounded_restrictLengthConcrete`: exact query-blowup factors (`q * ℓ n`,
  `q * (L n + 1)`, and `q`).
* `Cslib.Crypto.isOraclePPT_cbcMacToPrfConcrete`,
  `Cslib.Crypto.isOraclePPT_lengthPrependedToPrfConcrete`: uniform strict oracle-PPT witnesses
  for the concrete CBC-MAC and length-prepended reductions.
* `Cslib.Crypto.indistinguishableWithin_cbcMac_prefixFree_of_prfQueries`,
  `Cslib.Crypto.indistinguishableWithin_cbcMac_fixedBlock_of_prfQueries`,
  `Cslib.Crypto.indistinguishableWithin_lengthPrependedCbcMac_of_prfQueries`: concrete `(t, q, ε)`
  `Game.IndistinguishableWithin` PRF bounds for prefix-free basic CBC-MAC, fixed-block CBC-MAC,
  and length-prepended CBC-MAC.
* `Cslib.Crypto.succWithin_cbcMac_fixedBlock_macSufCmaOn_of_prfQueries`,
  `Cslib.Crypto.succWithin_cbcMac_fixedBlock_macEufCmaOn_of_prfQueries`,
  `Cslib.Crypto.succWithin_lengthPrependedCbcMac_macSufCmaOn_of_prfQueries`,
  `Cslib.Crypto.succWithin_lengthPrependedCbcMac_macEufCmaOn_of_prfQueries`: concrete `(t, q, ε)`
  `Game.SuccWithin` SUF-CMA and EUF-CMA bounds (`ε_PRF + (q + 1)² (ℓ n)² / 2ⁿ⁺¹ + 1 / 2ⁿ`).
* `Cslib.Crypto.advantage_cbcMac_le_of_withinTimeAndQueries`,
  `Cslib.Crypto.advantage_lengthPrependedCbcMac_le_of_withinTimeAndQueries`,
  `Cslib.Crypto.succProbability_sufCmaGame_cbcFixedBlockMAC_le_of_withinTimeAndQueries`,
  `Cslib.Crypto.succProbability_eufCmaGame_cbcFixedBlockMAC_le_of_withinTimeAndQueries`:
  concrete `(t, q, ε)` reduction transfers under `WithinTimeAndQueries` PRF security.
* `Cslib.Crypto.not_succWithin_cbcMacFamily_withinTimeAndQueries`: concrete non-vacuity separation
  via the `1`-query length-extension forger `cbcExtensionForger`.
* `Cslib.Crypto.prefixFreePRF_cbcMac_of_withinTimeAndQueries`,
  `Cslib.Crypto.prfOver_cbcMac_of_withinTimeAndQueries`,
  `Cslib.Crypto.prfOn_lengthPrependedCbcMac_of_withinTimeAndQueries`,
  `Cslib.Crypto.macSufCmaOn_lengthPrependedCbcMac_of_withinTimeAndQueries`,
  `Cslib.Crypto.macEufCmaOn_lengthPrependedCbcMac_of_withinTimeAndQueries`,
  `Cslib.Crypto.sufCma_cbcFixedBlockMAC_of_withinTimeAndQueries`,
  `Cslib.Crypto.eufCma_cbcFixedBlockMAC_of_withinTimeAndQueries`,
  `Cslib.Crypto.sufCma_lengthPrependedBlockMAC_of_withinTimeAndQueries`,
  `Cslib.Crypto.eufCma_lengthPrependedBlockMAC_of_withinTimeAndQueries`: asymptotic recovery
  from concrete `(t, q, ε)` PRF security.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 6.3 (Theorem 6.2), Section 6.4 (Theorem 6.3, Section 6.4.3), Section 6.6 (Theorem 6.8).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Transparent query-bounded CBC-MAC adapters -/

/-- One transparent CBC-MAC step issuing one external `n`-truncated PRF query. -/
@[expose] def cbcMacStepConcrete (n : ℕ) :
    List (List Bool) × List Bool → WordOracleComp Unit (List (List Bool) × List Bool)
  | (blocks, state) =>
    (fun tag => (blocks.tail, tag)) <$>
      (List.take n <$>
        ProbOracleComp.query ((), List.zipWith xor state (blocks.headD [])))

/-- Transparent block-by-block CBC-MAC oracle evaluator matching `cbcMacQueries` against every
deterministic word oracle. -/
@[expose] def cbcMacQueriesConcrete (n : ℕ) (msg : List Bool) : WordOracleComp Unit (List Bool) :=
  let blocks := BitString.listRows (msg.length / n) n msg
  Prod.snd <$>
    OracleComp.iterate blocks.length (cbcMacStepConcrete n) (blocks, List.replicate n false)

/-- Transparent domain-guarded PRF distinguisher for basic CBC-MAC on `cbcBlockValid ℓ`. -/
@[expose] def cbcMacQueryConcrete (ℓ : ℕ → ℕ) (n : ℕ) (request : Unit × List Bool) :
    WordOracleComp Unit (List Bool) :=
  if cbcBlockValid ℓ n request.2 then cbcMacQueriesConcrete n request.2 else pure []

/-- Transparent PRF distinguisher reduction for basic CBC-MAC on `cbcBlockValid ℓ`. -/
@[expose] def cbcMacToPrfConcrete (ℓ : ℕ → ℕ) (adversary : OracleDistinguisher) :
    OracleDistinguisher := fun n aux =>
  OracleComp.interpret
    (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
      (cbcMacQueryConcrete ℓ n))
    (adversary n aux)

/-- Transparent domain-guarded query evaluator for length-prepended CBC-MAC on `lpBlockValid L`. -/
@[expose] def lengthPrependedQueryConcrete (L : ℕ → ℕ) (n : ℕ) (request : Unit × List Bool) :
    WordOracleComp Unit (List Bool) :=
  if lpBlockValid L n request.2 then
    cbcMacQueriesConcrete n (prependLengthWord n request.2)
  else
    pure []

/-- Transparent PRF distinguisher reduction for length-prepended CBC-MAC on `lpBlockValid L`. -/
@[expose] def lengthPrependedToPrfConcrete (L : ℕ → ℕ) (adversary : OracleDistinguisher) :
    OracleDistinguisher := fun n aux =>
  OracleComp.interpret
    (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
      (lengthPrependedQueryConcrete L n))
    (adversary n aux)

/-- Transparent fixed-length query guard passing only requests of length `inLen n`. -/
@[expose] def restrictLengthQueryConcrete (inLen : ℕ → ℕ) (n : ℕ) (request : Unit × List Bool) :
    WordOracleComp Unit (List Bool) :=
  if request.2.length == inLen n then
    List.take n <$> ProbOracleComp.query request
  else
    pure []

/-- Transparent fixed-length distinguisher adapter rejecting queries not of length `inLen n`. -/
@[expose] def restrictLengthConcrete (inLen : ℕ → ℕ) (adversary : OracleDistinguisher) :
    OracleDistinguisher := fun n aux =>
  OracleComp.interpret
    (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
      (restrictLengthQueryConcrete inLen n))
    (adversary n aux)

/-! ### Query budgets and deterministic-oracle equivalences -/

private theorem iterate_cbcMacStepConcrete_isQueryBounded (n : ℕ) :
    ∀ k s, ProbOracleComp.IsQueryBounded (OracleComp.iterate k (cbcMacStepConcrete n) s) k
  | 0, s => OracleComp.IsCostBounded.pure s 0
  | k + 1, s => by
    have hstep : ProbOracleComp.IsQueryBounded (cbcMacStepConcrete n s) 1 := by
      simp only [cbcMacStepConcrete, ProbOracleComp.IsQueryBounded,
        OracleComp.isCostBounded_map_iff]
      exact ProbOracleComp.IsQueryBounded.query _
    rw [OracleComp.iterate_succ_bind]
    exact (hstep.bind fun s' => iterate_cbcMacStepConcrete_isQueryBounded n k s').mono
      (Nat.add_comm 1 k).le

/-- `cbcMacQueriesConcrete n msg` issues at most `msg.length / n` external PRF queries. -/
theorem isQueryBounded_cbcMacQueriesConcrete (n : ℕ) (msg : List Bool) :
    (cbcMacQueriesConcrete n msg).IsQueryBounded (msg.length / n) := by
  rw [cbcMacQueriesConcrete, ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
  simpa only [BitString.length_listRows] using
    iterate_cbcMacStepConcrete_isQueryBounded n (msg.length / n)
      (BitString.listRows (msg.length / n) n msg, List.replicate n false)

private theorem div_le_of_cbcBlockValid {ℓ : ℕ → ℕ} {n : ℕ} {msg : List Bool}
    (hv : cbcBlockValid ℓ n msg = true) : msg.length / n ≤ ℓ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cbcBlockValid] at hv
    omega
  · simp only [cbcBlockValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact Nat.div_le_of_le_mul (hv.2.trans_eq (Nat.mul_comm _ _))

private theorem prepend_div_le_of_lpBlockValid {L : ℕ → ℕ} {n : ℕ} {msg : List Bool}
    (hv : lpBlockValid L n msg = true) :
    (prependLengthWord n msg).length / n ≤ L n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [prependLengthWord]
  · have hlen := (lpBlockValid_spec hv).2
    have hp : (prependLengthWord n msg).length = n + msg.length := by
      simp [prependLengthWord, BitString.length_lowBits]
    rw [hp]
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm n (L n)]
    omega

/-- `cbcMacToPrfConcrete ℓ adversary` multiplies query count by at most `ℓ n`. -/
theorem isQueryBounded_cbcMacToPrfConcrete (ℓ : ℕ → ℕ) (adversary : OracleDistinguisher)
    {n q : ℕ} (hq : (adversary n []).IsQueryBounded q) :
    (cbcMacToPrfConcrete ℓ adversary n []).IsQueryBounded (q * ℓ n) := by
  rw [cbcMacToPrfConcrete, ← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate]
  refine ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0) (cost := fun _ => ℓ n)
    (fun req => ?_) (hq.mul_of_le (c := ℓ n) fun req => by cases req <;> simp)
  dsimp only [cbcMacQueryConcrete]
  split_ifs with hv
  · exact (isQueryBounded_cbcMacQueriesConcrete n req.2).mono (div_le_of_cbcBlockValid hv)
  · exact OracleComp.IsCostBounded.pure [] (ℓ n)

/-- `lengthPrependedToPrfConcrete L adversary` multiplies query count by at most `L n + 1`. -/
theorem isQueryBounded_lengthPrependedToPrfConcrete (L : ℕ → ℕ) (adversary : OracleDistinguisher)
    {n q : ℕ} (hq : (adversary n []).IsQueryBounded q) :
    (lengthPrependedToPrfConcrete L adversary n []).IsQueryBounded (q * (L n + 1)) := by
  rw [lengthPrependedToPrfConcrete, ← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate]
  refine ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0) (cost := fun _ => L n + 1)
    (fun req => ?_) (hq.mul_of_le (c := L n + 1) fun req => by cases req <;> simp)
  dsimp only [lengthPrependedQueryConcrete]
  split_ifs with hv
  · exact (isQueryBounded_cbcMacQueriesConcrete n _).mono (prepend_div_le_of_lpBlockValid hv)
  · exact OracleComp.IsCostBounded.pure [] (L n + 1)

/-- `restrictLengthConcrete inLen adversary` preserves query count `q`. -/
theorem isQueryBounded_restrictLengthConcrete (inLen : ℕ → ℕ) (adversary : OracleDistinguisher)
    {n q : ℕ} (hq : (adversary n []).IsQueryBounded q) :
    (restrictLengthConcrete inLen adversary n []).IsQueryBounded q := by
  rw [restrictLengthConcrete, ← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate]
  refine ProbOracleComp.IsQueryBounded.simulate (fun req => ?_) hq
  dsimp only [restrictLengthQueryConcrete]
  split_ifs
  · simp only [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _
  · exact OracleComp.IsCostBounded.pure [] 1

private theorem isOraclePPTOn_cbcMacStepConcrete :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encUnary encBits) (encProd (encList encBits) encBits))
      (encProd (encList encBits) encBits)
      (fun p => cbcMacStepConcrete p.1.1 p.2) := by
  let EStep := encProd (encProd encUnary encBits) (encProd (encList encBits) encBits)
  have hquery : IsOraclePPTOn (Operation := Unit) EStep encBits
      (fun p : (ℕ × List Bool) × (List (List Bool) × List Bool) =>
        List.take p.1.1 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), List.zipWith xor p.2.2 (p.2.1.headD []))) :=
    IsOraclePPTOn.query_take ()
      (ComputableInPolyTime.bitsZipWithInput xor (by dsimp only [EStep]; fun_prop)
        (by dsimp only [EStep]; fun_prop))
      (by dsimp only [EStep]; fun_prop)
  have hp := ComputableInPolyTime.id' (encIn := encProd EStep encBits)
  exact hquery.map_with (f := fun p tag => (p.2.1.tail, tag))
    (((ComputableInPolyTime.tail (encA := encBits) (encL := encList encBits)).comp
      hp.fst'.snd'.fst').prod hp.snd')

private theorem isOraclePPTOn_cbcMacQueriesConcrete :
    IsOraclePPTOn (Operation := Unit) (encProd encUnary encBits) encBits
      (fun p => cbcMacQueriesConcrete p.1 p.2) := by
  let EIn := encProd encUnary encBits
  let EState := encProd (encList encBits) encBits
  have hn : ComputableInPolyTime (fun a : ℕ × List Bool => a.1) EIn encUnary := by fun_prop
  have hblocks : ComputableInPolyTime
      (fun a : ℕ × List Bool => BitString.listRows (a.2.length / a.1) a.1 a.2)
      EIn (encList encBits) :=
    ComputableInPolyTime.bitsRowsWithInput (by fun_prop) hn (by fun_prop)
  refine (IsOraclePPTOn.iterateWith_of_bounded_growth (stateEncoding := EState)
    (initial := fun a : ℕ × List Bool =>
      (BitString.listRows (a.2.length / a.1) a.1 a.2, List.replicate a.1 false))
    (count := fun a : ℕ × List Bool => (BitString.listRows (a.2.length / a.1) a.1 a.2).length)
    (step := fun (a : ℕ × List Bool) s => cbcMacStepConcrete a.1 s)
    ((ComputableInPolyTime.length_list encBits).comp hblocks)
    (hblocks.prod ((ComputableInPolyTime.bitsReplicate false).comp hn))
    isOraclePPTOn_cbcMacStepConcrete (growth := fun a : ℕ × List Bool => a.1) hn.polyBounded
    ?_).map (f := Prod.snd) (by dsimp only [EState]; fun_prop)
  intro a ⟨blocks, state⟩ next hnext
  obtain ⟨tag, htag, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
  obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp htag
  have htailLen : (encList encBits blocks.tail).length ≤ (encList encBits blocks).length :=
    ((List.tail_sublist blocks).flatMap (delimit ∘ encBits)).length_le
  have htake := List.length_take_le a.1 raw
  simp only [EState, length_encProd, encBits_apply]
  omega

private theorem length_le_of_mem_support_cbcMacQueriesConcrete (n : ℕ) (msg reply : List Bool)
    (hreply : reply ∈ OracleComp.support (cbcMacQueriesConcrete n msg)) : reply.length ≤ n := by
  dsimp only [cbcMacQueriesConcrete] at hreply
  obtain ⟨⟨_, tag⟩, hstate, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
  refine OracleComp.iterate_invariant (invariant := fun _ (_, s) => s.length ≤ n)
    (by simp) (fun _ _ _ _ next hnext => ?_) _ hstate
  obtain ⟨c, hc, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
  obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hc
  exact List.length_take_le n raw

private theorem isOraclePPT_wordGuard_concrete
    {valid : ℕ → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun a : ℕ × List Bool => valid a.1 a.2)
      (encProd encUnary encBits) encBool)
    {call : ℕ × List Bool → WordOracleComp Unit (List Bool)}
    (hcall : IsOraclePPTOn (encProd encUnary encBits) encBits call)
    (hlen : ∀ n msg reply, reply ∈ OracleComp.support (call (n, msg)) → reply.length ≤ n)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (fun n aux =>
      OracleComp.interpret
        (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
          (fun req => if valid n req.2 then call (n, req.2) else pure []))
        (adversary n aux)) := by
  let ECall := encProd (encProd encUnary encBits) (encProd (encFinEnum Unit) encBits)
  let guard : ℕ → Unit × List Bool → WordOracleComp Unit (List Bool) :=
    fun n req => if valid n req.2 then call (n, req.2) else pure []
  have hpair : ComputableInPolyTime
      (fun c : (ℕ × List Bool) × (Unit × List Bool) => (c.1.1, c.2.2))
      ECall (encProd encUnary encBits) := by
    dsimp only [ECall]; fun_prop
  have hhandler : IsOraclePPTOn ECall encBits
      (fun c : (ℕ × List Bool) × (Unit × List Bool) => guard c.1.1 c.2) :=
    IsOraclePPTOn.cond (hvalid.comp hpair) (hcall.preprocess hpair)
      (ComputableInPolyTime.const []).isPPTOn.isOraclePPTOn
  refine (hadversary.on.interpret_preprocess_open' (operationEncoding := encFinEnum Unit)
    (handler := fun c => guard c.1) (prepare := id) (resources := fun c _ => c.1)
    ComputableInPolyTime.id' hhandler (by polytime) ?_).isOraclePPT
  intro caller request reply hreply
  dsimp only [guard] at hreply
  split_ifs at hreply
  · exact hlen caller.1 request.2 reply hreply
  · rw [OracleComp.eq_of_mem_supportWith_pure hreply]
    exact Nat.zero_le _

/-- `cbcMacToPrfConcrete ℓ adversary` is uniform strict oracle PPT whenever `ℓ` is unary
polynomial-time and `adversary` is uniform strict oracle PPT. -/
theorem isOraclePPT_cbcMacToPrfConcrete {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) {adversary : OracleDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (cbcMacToPrfConcrete ℓ adversary) :=
  isOraclePPT_wordGuard_concrete (computableInPolyTime_cbcBlockValid hℓ)
    isOraclePPTOn_cbcMacQueriesConcrete length_le_of_mem_support_cbcMacQueriesConcrete hadversary

/-- `lengthPrependedToPrfConcrete L adversary` is uniform strict oracle PPT whenever `L` is unary
polynomial-time and `adversary` is uniform strict oracle PPT. -/
theorem isOraclePPT_lengthPrependedToPrfConcrete {L : ℕ → ℕ}
    (hL : ComputableInPolyTime L encUnary encUnary) {adversary : OracleDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (lengthPrependedToPrfConcrete L adversary) := by
  have hn : ComputableInPolyTime (fun a : ℕ × List Bool => a.1)
      (encProd encUnary encBits) encUnary := by fun_prop
  have hprep : ComputableInPolyTime (fun a : ℕ × List Bool => prependLengthWord a.1 a.2)
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsLow hn
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_div'
          (ComputableInPolyTime.length_bits.comp (by fun_prop)) hn))) (by fun_prop)
  exact isOraclePPT_wordGuard_concrete (computableInPolyTime_lpBlockValid hL)
    (isOraclePPTOn_cbcMacQueriesConcrete.preprocess (hn.prod hprep))
    (fun n msg reply h =>
      length_le_of_mem_support_cbcMacQueriesConcrete n (prependLengthWord n msg) reply h)
    hadversary

/-- Restricting queries to a single length `inLen n` makes `restrictLengthConcrete` prefix-free
on every domain `valid`. -/
theorem isPrefixFreeOn_restrictLengthConcrete {valid : List Bool → Bool} {outLen : ℕ}
    (inLen : ℕ → ℕ) (adversary : OracleDistinguisher) (n : ℕ) :
    IsPrefixFreeOn valid outLen (restrictLengthConcrete inLen adversary n []) := by
  have hq : ∀ req : Unit × List Bool, (restrictLengthQueryConcrete inLen n req).QueriesSatisfy
      fun q => q.2.length = inLen n := fun req => by
    unfold restrictLengthQueryConcrete
    split_ifs with hv
    · exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
        (ProbOracleComp.QueriesSatisfy.query (beq_iff_eq.mp hv))
    · exact OracleComp.QueriesSatisfy.pure []
  rw [restrictLengthConcrete, ← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate]
  intro oracle _ _ res hres x hx _ y hy _ hxy hpre
  have hQueries := ProbOracleComp.queriesSatisfy_simulate hq (adversary n [])
  exact hxy (hpre.eq_of_length
    ((mem_wordQueryRunDist_of_queriesSatisfy oracle hQueries hres hx).trans
      (mem_wordQueryRunDist_of_queriesSatisfy oracle hQueries hres hy).symm))

private theorem run_cbcMacQueriesConcrete {n : ℕ} (g : List Bool → List Bool) (msg : List Bool) :
    (cbcMacQueriesConcrete n msg).run (fun request => pure (g request.2)) =
      pure (cbcMacWord (fun _ x => g x) n [] msg) := by
  have hloop (xs : List (List Bool)) (state : List Bool) :
      ProbOracleComp.run (OracleComp.iterate xs.length (cbcMacStepConcrete n) (xs, state))
        (fun request => pure (g request.2)) =
      pure ([], xs.foldl (fun s b => (g (List.zipWith xor s b)).take n) state) := by
    induction xs generalizing state with
    | nil => rfl
    | cons m xs ih =>
      rw [List.length_cons, OracleComp.iterate_succ_bind, ProbOracleComp.run_bind]
      simp only [cbcMacStepConcrete, List.headD_cons, List.tail_cons, ProbOracleComp.run_map,
        ProbOracleComp.run_query, map_pure, pure_bind, List.foldl_cons]
      exact ih _
  rw [cbcMacQueriesConcrete, ProbOracleComp.run_map, hloop, map_pure, cbcMacWord]

private theorem eval_run_cbcMacToPrfConcrete_eq (ℓ : ℕ → ℕ) (adversary : OracleDistinguisher)
    (n : ℕ) (g : List Bool → List Bool) :
    ProbComp.eval ((cbcMacToPrfConcrete ℓ adversary n []).run fun req => pure (g req.2)) =
      ProbComp.eval
        ((cbcMacToPrfDistinguisher ℓ adversary n []).run fun req => pure (g req.2)) := by
  rw [cbcMacToPrfConcrete, cbcMacToPrfDistinguisher,
    ← OracleComp.substitute_eq_interpret, ← OracleComp.substitute_eq_interpret,
    ← ProbOracleComp.simulate, ← ProbOracleComp.simulate,
    ProbOracleComp.run_simulate, ProbOracleComp.run_simulate]
  congr 2; funext req
  dsimp only [cbcMacQueryConcrete, cbcMacQuery]
  split_ifs
  · rw [run_cbcMacQueriesConcrete, run_cbcMacQueries]
  · rfl

private theorem eval_run_lengthPrependedToPrfConcrete_eq (L : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ) (g : List Bool → List Bool) :
    ProbComp.eval
        ((lengthPrependedToPrfConcrete L adversary n []).run fun req => pure (g req.2)) =
      ProbComp.eval
        ((lengthPrependedToPrfDistinguisher L adversary n []).run fun req => pure (g req.2)) := by
  rw [lengthPrependedToPrfConcrete, lengthPrependedToPrfDistinguisher,
    ← OracleComp.substitute_eq_interpret, ← OracleComp.substitute_eq_interpret,
    ← ProbOracleComp.simulate, ← ProbOracleComp.simulate,
    ProbOracleComp.run_simulate, ProbOracleComp.run_simulate]
  congr 2; funext req
  dsimp only [lengthPrependedQueryConcrete, lengthPrependedQuery]
  split_ifs
  · rw [run_cbcMacQueriesConcrete, run_cbcMacQueries]
  · rfl

/-- `cbcMacToPrfConcrete` agrees in distribution with `cbcMacToPrfDistinguisher` in `prfRealGame`.
-/
theorem eval_prfRealGame_cbcMacToPrfConcrete (family : List Bool → List Bool → List Bool)
    (ℓ : ℕ → ℕ) (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfRealGame id family (cbcMacToPrfConcrete ℓ adversary) n) =
      ProbComp.eval (prfRealGame id family (cbcMacToPrfDistinguisher ℓ adversary) n) := by
  simp only [prfRealGame, id_eq, ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun key _ => ?_
  exact eval_run_cbcMacToPrfConcrete_eq ℓ adversary n (prfOracle family n key)

/-- `cbcMacToPrfConcrete` agrees in distribution with `cbcMacToPrfDistinguisher` in
`prfIdealGame`. -/
theorem eval_prfIdealGame_cbcMacToPrfConcrete (ℓ : ℕ → ℕ) (adversary : OracleDistinguisher)
    (n : ℕ) :
    ProbComp.eval (prfIdealGame id id (cbcMacToPrfConcrete ℓ adversary) n) =
      ProbComp.eval (prfIdealGame id id (cbcMacToPrfDistinguisher ℓ adversary) n) := by
  simp only [prfIdealGame, id_eq, ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun table _ => ?_
  exact eval_run_cbcMacToPrfConcrete_eq ℓ adversary n (randomFunctionOracle n table)

/-- `lengthPrependedToPrfConcrete` agrees in distribution with `lengthPrependedToPrfDistinguisher`
in `prfRealGame`. -/
theorem eval_prfRealGame_lengthPrependedToPrfConcrete (family : List Bool → List Bool → List Bool)
    (L : ℕ → ℕ) (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfRealGame id family (lengthPrependedToPrfConcrete L adversary) n) =
      ProbComp.eval (prfRealGame id family (lengthPrependedToPrfDistinguisher L adversary) n) := by
  simp only [prfRealGame, id_eq, ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun key _ => ?_
  exact eval_run_lengthPrependedToPrfConcrete_eq L adversary n (prfOracle family n key)

/-- `lengthPrependedToPrfConcrete` agrees in distribution with `lengthPrependedToPrfDistinguisher`
in `prfIdealGame`. -/
theorem eval_prfIdealGame_lengthPrependedToPrfConcrete (L : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfIdealGame id id (lengthPrependedToPrfConcrete L adversary) n) =
      ProbComp.eval (prfIdealGame id id (lengthPrependedToPrfDistinguisher L adversary) n) := by
  simp only [prfIdealGame, id_eq, ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun table _ => ?_
  exact eval_run_lengthPrependedToPrfConcrete_eq L adversary n (randomFunctionOracle n table)

private theorem eval_prfRealGameOn_restrictLengthConcrete
    {valid : ℕ → List Bool → Bool} (inLen : ℕ → ℕ)
    {tagFamily : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, valid key.length query = true →
      (tagFamily key query).length = key.length)
    {n : ℕ} (hsub : ∀ w : List Bool, w.length = inLen n → valid n w = true)
    (adversary : OracleDistinguisher) :
    ProbComp.eval
        (prfRealGameOn valid tagFamily (restrictLengthConcrete inLen adversary) n) =
      ProbComp.eval (prfRealGame inLen tagFamily adversary n) := by
  rw [← eval_prfRealGameOn_length_eq]
  unfold prfRealGameOn restrictLengthConcrete
  simp only [ProbComp.eval_bind, BitString.eval_sampleList]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.run_simulate]
  have hk : key.length = n := BitString.length_of_mem_support_uniformList hkey
  congr 2; funext ⟨⟨⟩, req⟩
  dsimp only [restrictLengthQueryConcrete, prfOracleOn]
  by_cases hq : req.length = inLen n
  · have hv : valid n req = true := hsub req hq
    have ht : (tagFamily key req).length = n := hk ▸ hlen key req (hk.symm ▸ hv)
    simp only [hq, beq_self_eq_true, ↓reduceIte]
    rw [ProbOracleComp.run_map, ProbOracleComp.run_query]
    simp [hv, List.take_of_length_le ht.le]
  · simp [hq]

private theorem lookup_map_take_cbc {n : ℕ} (q : List Bool) :
    ∀ cache : List (List Bool × List Bool),
      (cache.map fun (k, v) => (k, v.take n)).lookup q = (cache.lookup q).map (List.take n)
  | [] => rfl
  | (k, v) :: rest => by
    simp only [List.map_cons, List.lookup_cons]
    cases q == k
    · exact lookup_map_take_cbc q rest
    · rfl

private theorem eval_prfIdealGameOn_restrictLengthConcrete
    {valid : ℕ → List Bool → Bool} (inLen : ℕ → ℕ) {n : ℕ}
    (hsub : ∀ w : List Bool, w.length = inLen n → valid n w = true)
    (adversary : OracleDistinguisher) :
    ProbComp.eval (prfIdealGameOn valid id (restrictLengthConcrete inLen adversary) n) =
      ProbComp.eval (prfIdealGame inLen id adversary n) := by
  rw [← eval_prfIdealGameOn_length_eq, prfIdealGameOn, id_eq, ProbComp.eval_map,
    restrictLengthConcrete, ← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.eval_run_interpret, ProbOracleComp.interpret_simulate,
    ← ProbOracleComp.runWith_eq_run_interpret]
  let rep : List (List Bool × List Bool) → List (List Bool × List Bool) :=
    List.map fun (k, v) => (k, v.take n)
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun req =>
      OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (fun r state => (cachedRandomFunctionOracle (valid n) n r.2 state).eval))
        (restrictLengthQueryConcrete inLen n req))
    (oracle' := fun req s =>
      (cachedRandomFunctionOracle (fun q => q.length == inLen n) n req.2 s).eval)
    (represent := rep)
    (step := fun req cache => by
      change (StateT.run (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
            (fun r state => (cachedRandomFunctionOracle (valid n) n r.2 state).eval))
          (restrictLengthQueryConcrete inLen n req)) cache).map _ = _
      rw [← ProbOracleComp.runWith_eq_run_interpret]
      unfold restrictLengthQueryConcrete cachedRandomFunctionOracle cachedSamplerOracle
      by_cases hq : req.2.length = inLen n
      · have hv : valid n req.2 = true := hsub req.2 hq
        simp only [hq, beq_self_eq_true, ↓reduceIte, hv, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, ProbComp.eval_memoize,
          BitString.eval_sampleList, PMF.map_comp]
        rw [memoize, memoize, lookup_map_take_cbc]
        cases cache.lookup req.2 with
        | some v => simp [rep, PMF.pure_map]
        | none =>
          simp only [← PMF.bind_pure_comp, pmf_norm]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun v hvMem => ?_
          have hvLen : v.length = n := BitString.length_of_mem_support_uniformList hvMem
          simp [rep, List.take_of_length_le hvLen.le]
      · simp [hq, ProbOracleComp.runWith_pure, ProbComp.eval_pure])
    (adversary n []) []
  rw [prfIdealGameOn, ProbComp.eval_map, ProbOracleComp.eval_run_interpret,
    ← ProbOracleComp.runWith_eq_run_interpret]
  have hfst := congrArg (PMF.map Prod.fst) hsim
  simp only [PMF.map_comp, Function.comp_def, rep, List.map_nil] at hfst
  simpa only [id_eq] using hfst

/-! ### Prefix-free and fixed-block basic CBC-MAC PRF security -/

/-- **Concrete prefix-free CBC-MAC advantage bound** using the query-bounded transparent reduction
`cbcMacToPrfConcrete ℓ adversary` (making at most `q * ℓ n` PRF queries). -/
theorem advantage_cbcMac_concrete_le {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) (adversary : OracleDistinguisher) {n q : ℕ}
    (hq : (adversary n []).IsQueryBounded q)
    (hpf : IsPrefixFreeOn (cbcBlockValid ℓ n) n (adversary n [])) :
    Game.advantage
        (ProbComp.eval (prfRealGameOn (cbcBlockValid ℓ) (cbcMacFamily family) adversary n))
        (ProbComp.eval (prfIdealGameOn (cbcBlockValid ℓ) id adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family (cbcMacToPrfConcrete ℓ adversary) n))
        (ProbComp.eval (prfIdealGame id id (cbcMacToPrfConcrete ℓ adversary) n)) +
      (q : ℝ≥0) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) := by
  rw [eval_prfRealGame_cbcMacToPrfConcrete, eval_prfIdealGame_cbcMacToPrfConcrete]
  exact advantage_cbcMac_le hlen ℓ adversary hq hpf

/-- Query-bounded concrete prefix-free CBC-MAC PRF security. -/
theorem indistinguishableWithin_cbcMac_prefixFree_queries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (prfRealGameOn (cbcBlockValid ℓ) (cbcMacFamily family) adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGameOn (cbcBlockValid ℓ) id adversary n))
      (fun n q adversary =>
        Game.WithinQueries n q adversary ∧ IsPrefixFreeOn (cbcBlockValid ℓ n) n (adversary n []))
      (fun n q => ε_prf n (q * ℓ n) + (q : ℝ≥0) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n)) := by
  rintro n q adversary ⟨hq, hpf⟩
  refine (advantage_cbcMac_concrete_le hlen ℓ adversary hq hpf).trans (add_le_add ?_ le_rfl)
  exact hprf n (q * ℓ n) _ (isQueryBounded_cbcMacToPrfConcrete ℓ adversary hq)

/-- Concrete `(t, q, ε)` `WithinTimeAndQueries` prefix-free CBC-MAC PRF security against a
query-bounded PRF. -/
theorem indistinguishableWithin_cbcMac_prefixFree_of_prfQueries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (prfRealGameOn (cbcBlockValid ℓ) (cbcMacFamily family) adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGameOn (cbcBlockValid ℓ) id adversary n))
      (fun n r adversary =>
        Game.WithinTimeAndQueries encBool n r adversary ∧
          IsPrefixFreeOn (cbcBlockValid ℓ n) n (adversary n []))
      (fun n r => ε_prf n (r.2 * ℓ n) + (r.2 : ℝ≥0) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n)) :=
  fun n r adversary ⟨⟨_, hq⟩, hpf⟩ =>
    indistinguishableWithin_cbcMac_prefixFree_queries hlen ℓ hprf n r.2 adversary ⟨hq, hpf⟩

/-- **Concrete `(t, q, ε)` reduction bound for prefix-free CBC-MAC** against a PRF assumed secure
under `Game.WithinTimeAndQueries`. -/
theorem advantage_cbcMac_le_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (adversary : OracleDistinguisher) {n q t_red : ℕ}
    (hq : (adversary n []).IsQueryBounded q)
    (hpf : IsPrefixFreeOn (cbcBlockValid ℓ n) n (adversary n []))
    (ht : Game.WithinOracleTime encBool n t_red (cbcMacToPrfConcrete ℓ adversary)) :
    Game.advantage
        (ProbComp.eval (prfRealGameOn (cbcBlockValid ℓ) (cbcMacFamily family) adversary n))
        (ProbComp.eval (prfIdealGameOn (cbcBlockValid ℓ) id adversary n)) ≤
      ε_prf n (t_red, q * ℓ n) + (q : ℝ≥0) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) := by
  refine (advantage_cbcMac_concrete_le hlen ℓ adversary hq hpf).trans (add_le_add ?_ le_rfl)
  exact hprf n (t_red, q * ℓ n) _ ⟨ht, isQueryBounded_cbcMacToPrfConcrete ℓ adversary hq⟩

private theorem fixedBlock_sub_cbcBlockValid {ℓ : ℕ → ℕ} {n : ℕ} (hn : 0 < n)
    (hpos : 0 < ℓ n) (w : List Bool) (hw : w.length = ℓ n * n) :
    cbcBlockValid ℓ n w = true := by
  simp [cbcBlockValid, hw, hn, hpos, Nat.mul_mod_left]

/-- Query-bounded concrete PRF security for fixed-block basic CBC-MAC (valid at `n ≥ 1` with
`0 < ℓ n`). -/
theorem indistinguishableWithin_cbcMac_fixedBlock_queries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) (hpos : ∀ n, 0 < ℓ n) {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (prfRealGame (fun m => ℓ m * m) (cbcMacFamily family) adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame (fun m => ℓ m * m) id adversary n))
      Game.WithinQueries
      (fun n q =>
        if n = 0 then 1
        else ε_prf n (q * ℓ n) + (q : ℝ≥0) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n)) := by
  intro n q adversary hq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte]
    exact Game.advantage_le_one _ _
  · simp only [hn.ne', ↓reduceIte]
    have hsub := fixedBlock_sub_cbcBlockValid hn (hpos n)
    rw [← eval_prfRealGameOn_restrictLengthConcrete (fun m => ℓ m * m)
        (fun key _ _ => length_cbcMacFamily hlen key _) hsub adversary,
      ← eval_prfIdealGameOn_restrictLengthConcrete (fun m => ℓ m * m) hsub adversary]
    exact indistinguishableWithin_cbcMac_prefixFree_queries hlen ℓ hprf n q
      (restrictLengthConcrete (fun m => ℓ m * m) adversary)
      ⟨isQueryBounded_restrictLengthConcrete _ adversary hq,
        isPrefixFreeOn_restrictLengthConcrete _ adversary n⟩

/-- **Concrete `(t, q, ε)` `WithinTimeAndQueries` PRF security for fixed-block CBC-MAC** against a
query-bounded PRF (requiring no prefix-free hypothesis; valid at every `n ≥ 1` with `0 < ℓ n`). -/
theorem indistinguishableWithin_cbcMac_fixedBlock_of_prfQueries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) (hpos : ∀ n, 0 < ℓ n) {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (prfRealGame (fun m => ℓ m * m) (cbcMacFamily family) adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame (fun m => ℓ m * m) id adversary n))
      (Game.WithinTimeAndQueries encBool)
      (fun n r =>
        if n = 0 then 1
        else ε_prf n (r.2 * ℓ n) + (r.2 : ℝ≥0) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n)) :=
  fun n r adversary ⟨_, hq⟩ =>
    indistinguishableWithin_cbcMac_fixedBlock_queries hlen ℓ hpos hprf n r.2 adversary hq

/-- **Concrete `(t, q, ε)` reduction bound for fixed-block basic CBC-MAC** against a PRF assumed
secure under `Game.WithinTimeAndQueries`. -/
theorem advantage_cbcMac_fixedBlock_le_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) (hpos : ∀ n, 0 < ℓ n) {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (adversary : OracleDistinguisher) {n q t_red : ℕ}
    (hn : 0 < n) (hq : (adversary n []).IsQueryBounded q)
    (ht : Game.WithinOracleTime encBool n t_red
      (cbcMacToPrfConcrete ℓ (restrictLengthConcrete (fun m => ℓ m * m) adversary))) :
    Game.advantage
        (ProbComp.eval (prfRealGame (fun m => ℓ m * m) (cbcMacFamily family) adversary n))
        (ProbComp.eval (prfIdealGame (fun m => ℓ m * m) id adversary n)) ≤
      ε_prf n (t_red, q * ℓ n) + (q : ℝ≥0) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) := by
  have hsub := fixedBlock_sub_cbcBlockValid hn (hpos n)
  rw [← eval_prfRealGameOn_restrictLengthConcrete (fun m => ℓ m * m)
      (fun key _ _ => length_cbcMacFamily hlen key _) hsub adversary,
    ← eval_prfIdealGameOn_restrictLengthConcrete (fun m => ℓ m * m) hsub adversary]
  exact advantage_cbcMac_le_of_withinTimeAndQueries hlen ℓ hprf
    (restrictLengthConcrete (fun m => ℓ m * m) adversary)
    (isQueryBounded_restrictLengthConcrete _ adversary hq)
    (isPrefixFreeOn_restrictLengthConcrete _ adversary n) ht

/-! ### Variable-length length-prepended CBC-MAC PRF security -/

/-- **Concrete variable-length length-prepended CBC-MAC advantage bound** using the query-bounded
transparent reduction `lengthPrependedToPrfConcrete L adversary` (at most `q * (L n + 1)` PRF
queries whenever `L n < 2 ^ n`). -/
theorem advantage_lengthPrependedCbcMac_concrete_le {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (L : ℕ → ℕ) (adversary : OracleDistinguisher) {n q : ℕ}
    (hL : L n < 2 ^ n) (hq : (adversary n []).IsQueryBounded q) :
    Game.advantage
        (ProbComp.eval
          (prfRealGameOn (lpBlockValid L) (lengthPrependedCbcMacFamily family) adversary n))
        (ProbComp.eval (prfIdealGameOn (lpBlockValid L) id adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family (lengthPrependedToPrfConcrete L adversary) n))
        (ProbComp.eval (prfIdealGame id id (lengthPrependedToPrfConcrete L adversary) n)) +
      (q : ℝ≥0) ^ 2 * ((L n : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n) := by
  rw [eval_prfRealGame_lengthPrependedToPrfConcrete,
    eval_prfIdealGame_lengthPrependedToPrfConcrete]
  exact advantage_lengthPrependedCbcMac_le hlen L adversary hL hq

/-- Query-bounded concrete length-prepended CBC-MAC PRF security. -/
theorem indistinguishableWithin_lengthPrependedCbcMac_queries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (L : ℕ → ℕ) {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval
          (prfRealGameOn (lpBlockValid L) (lengthPrependedCbcMacFamily family) adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGameOn (lpBlockValid L) id adversary n))
      Game.WithinQueries
      (fun n q =>
        if L n < 2 ^ n then
          ε_prf n (q * (L n + 1)) + (q : ℝ≥0) ^ 2 * ((L n : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n)
        else 1) := by
  intro n q adversary hq
  by_cases hL : L n < 2 ^ n
  · simp only [hL, ↓reduceIte]
    refine (advantage_lengthPrependedCbcMac_concrete_le hlen L adversary hL hq).trans
      (add_le_add ?_ le_rfl)
    exact hprf n (q * (L n + 1)) _ (isQueryBounded_lengthPrependedToPrfConcrete L adversary hq)
  · simp only [hL, ↓reduceIte]
    exact Game.advantage_le_one _ _

/-- Concrete `(t, q, ε)` `WithinTimeAndQueries` PRF security for variable-length length-prepended
CBC-MAC against a query-bounded PRF. -/
theorem indistinguishableWithin_lengthPrependedCbcMac_of_prfQueries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (L : ℕ → ℕ) {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval
          (prfRealGameOn (lpBlockValid L) (lengthPrependedCbcMacFamily family) adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGameOn (lpBlockValid L) id adversary n))
      (Game.WithinTimeAndQueries encBool)
      (fun n r =>
        if L n < 2 ^ n then
          ε_prf n (r.2 * (L n + 1)) + (r.2 : ℝ≥0) ^ 2 * ((L n : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n)
        else 1) :=
  fun n r adversary ⟨_, hq⟩ =>
    indistinguishableWithin_lengthPrependedCbcMac_queries hlen L hprf n r.2 adversary hq

/-- **Concrete `(t, q, ε)` reduction bound for length-prepended CBC-MAC** against a PRF assumed
secure under `Game.WithinTimeAndQueries`. -/
theorem advantage_lengthPrependedCbcMac_le_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (L : ℕ → ℕ) {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (adversary : OracleDistinguisher) {n q t_red : ℕ}
    (hL : L n < 2 ^ n) (hq : (adversary n []).IsQueryBounded q)
    (ht : Game.WithinOracleTime encBool n t_red (lengthPrependedToPrfConcrete L adversary)) :
    Game.advantage
        (ProbComp.eval
          (prfRealGameOn (lpBlockValid L) (lengthPrependedCbcMacFamily family) adversary n))
        (ProbComp.eval (prfIdealGameOn (lpBlockValid L) id adversary n)) ≤
      ε_prf n (t_red, q * (L n + 1)) + (q : ℝ≥0) ^ 2 * ((L n : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n) := by
  refine (advantage_lengthPrependedCbcMac_concrete_le hlen L adversary hL hq).trans
    (add_le_add ?_ le_rfl)
  exact hprf n (t_red, q * (L n + 1)) _
    ⟨ht, isQueryBounded_lengthPrependedToPrfConcrete L adversary hq⟩

/-! ### Concrete `SUF-CMA` and `EUF-CMA` MAC security (`Game.SuccWithin`) -/

/-- Query-bounded concrete `SUFCMA` bound for fixed-block basic CBC-MAC on `ℓ n * n`-bit
messages against a query-bounded PRF. -/
theorem succWithin_cbcMac_fixedBlock_macSufCmaOn_queries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) (hpos : ∀ n, 0 < ℓ n) {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (fun m msg => msg.length == ℓ m * m) (cbcMacFamily family)
            adversary n))
      Game.WithinQueries
      (fun n q =>
        if n = 0 then 1
        else ε_prf n ((q + 1) * ℓ n) +
          ((q : ℝ≥0) + 1) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) + (1 : ℝ≥0) / 2 ^ n) := by
  intro n q adversary hq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte]
    exact Game.succProbability_le_one _
  · simp only [hn.ne', ↓reduceIte]
    have hmac := succProbability_macSufCmaGameOn_le
      (valid := fun m q => q.length == ℓ m * m)
      (fun key query _ => length_cbcMacFamily hlen key query) adversary n
    rw [eval_prfRealGameOn_length_eq, eval_prfIdealGameOn_length_eq] at hmac
    have hprfBound := indistinguishableWithin_cbcMac_fixedBlock_queries hlen ℓ hpos hprf n (q + 1)
      (macToPrfOnDistinguisher (fun m q => q.length == ℓ m * m) id adversary)
      (isQueryBounded_macToPrfOnDistinguisher _ id adversary hq)
    simp only [hn.ne', ↓reduceIte, Nat.cast_add, Nat.cast_one] at hprfBound
    exact hmac.trans (add_le_add hprfBound le_rfl)

/-- **Concrete `(t, q, ε)` `SUFCMA` bound for fixed-block basic CBC-MAC** against a query-bounded
PRF, using the domain predicate `fun m msg => msg.length == ℓ m * m`. -/
theorem succWithin_cbcMac_fixedBlock_macSufCmaOn_of_prfQueries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) (hpos : ∀ n, 0 < ℓ n) {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (fun m msg => msg.length == ℓ m * m) (cbcMacFamily family)
            adversary n))
      (Game.WithinTimeAndQueries (encProd encBits encBits))
      (fun n r =>
        if n = 0 then 1
        else ε_prf n ((r.2 + 1) * ℓ n) +
          ((r.2 : ℝ≥0) + 1) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) + (1 : ℝ≥0) / 2 ^ n) :=
  fun n r adversary ⟨_, hq⟩ =>
    succWithin_cbcMac_fixedBlock_macSufCmaOn_queries hlen ℓ hpos hprf n r.2 adversary hq

/-- **Concrete `(t, q, ε)` `EUFCMA` bound for fixed-block basic CBC-MAC** against a query-bounded
PRF. -/
theorem succWithin_cbcMac_fixedBlock_macEufCmaOn_of_prfQueries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) (hpos : ∀ n, 0 < ℓ n) {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macEufCmaGameOn (fun m msg => msg.length == ℓ m * m) (cbcMacFamily family)
            adversary n))
      (Game.WithinTimeAndQueries (encProd encBits encBits))
      (fun n r =>
        if n = 0 then 1
        else ε_prf n ((r.2 + 1) * ℓ n) +
          ((r.2 : ℝ≥0) + 1) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) + (1 : ℝ≥0) / 2 ^ n) := by
  intro n r adversary hw
  dsimp only
  rw [← eval_macSufCmaGameOn_eq_macEufCmaGameOn]
  exact succWithin_cbcMac_fixedBlock_macSufCmaOn_of_prfQueries hlen ℓ hpos hprf n r adversary hw

/-- **Concrete `(t, q, ε)` `macSufCmaGameOn` reduction transfer for fixed-block CBC-MAC** against a
PRF assumed secure under `Game.WithinTimeAndQueries`. -/
theorem succProbability_macSufCmaGameOn_fixedBlock_le_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) (hpos : ∀ n, 0 < ℓ n) {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (adversary : Forger) {n q t_red : ℕ}
    (hn : 0 < n) (hq : (adversary n []).IsQueryBounded q)
    (ht : Game.WithinOracleTime encBool n t_red
      (cbcMacToPrfConcrete ℓ
        (restrictLengthConcrete (fun m => ℓ m * m)
          (macToPrfOnDistinguisher (fun m msg => msg.length == ℓ m * m) id adversary)))) :
    Game.succProbability
        (ProbComp.eval
          (macSufCmaGameOn (fun m msg => msg.length == ℓ m * m) (cbcMacFamily family)
            adversary n)) ≤
      ε_prf n (t_red, (q + 1) * ℓ n) +
        ((q : ℝ≥0) + 1) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) + (1 : ℝ≥0) / 2 ^ n := by
  have hmac := succProbability_macSufCmaGameOn_le
    (valid := fun m q => q.length == ℓ m * m)
    (fun key query _ => length_cbcMacFamily hlen key query) adversary n
  rw [eval_prfRealGameOn_length_eq, eval_prfIdealGameOn_length_eq] at hmac
  have hprfBound := advantage_cbcMac_fixedBlock_le_of_withinTimeAndQueries hlen ℓ hpos hprf
    (macToPrfOnDistinguisher (fun m msg => msg.length == ℓ m * m) id adversary)
    hn (isQueryBounded_macToPrfOnDistinguisher _ id adversary hq) ht
  rw [Nat.cast_add, Nat.cast_one] at hprfBound
  exact hmac.trans (add_le_add hprfBound le_rfl)

/-- Query-bounded concrete `SUFCMA` bound for variable-length length-prepended CBC-MAC against a
query-bounded PRF. -/
theorem succWithin_lengthPrependedCbcMac_macSufCmaOn_queries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (L : ℕ → ℕ) {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (lpBlockValid L) (lengthPrependedCbcMacFamily family) adversary n))
      Game.WithinQueries
      (fun n q =>
        if L n < 2 ^ n then
          ε_prf n ((q + 1) * (L n + 1)) +
            ((q : ℝ≥0) + 1) ^ 2 * ((L n : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n) + (1 : ℝ≥0) / 2 ^ n
        else 1) := by
  intro n q adversary hq
  by_cases hL : L n < 2 ^ n
  · simp only [hL, ↓reduceIte]
    have hmac := succProbability_macSufCmaGameOn_le (valid := lpBlockValid L)
      (fun key query _ => length_lengthPrependedCbcMacFamily hlen key query) adversary n
    have hprfBound := indistinguishableWithin_lengthPrependedCbcMac_queries hlen L hprf n (q + 1)
      (macToPrfOnDistinguisher (lpBlockValid L) id adversary)
      (isQueryBounded_macToPrfOnDistinguisher (lpBlockValid L) id adversary hq)
    simp only [hL, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hprfBound
    exact hmac.trans (add_le_add hprfBound le_rfl)
  · simp only [hL, ↓reduceIte]
    exact Game.succProbability_le_one _

/-- **Concrete `(t, q, ε)` `SUFCMA` bound for length-prepended CBC-MAC** against a query-bounded
PRF. -/
theorem succWithin_lengthPrependedCbcMac_macSufCmaOn_of_prfQueries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (L : ℕ → ℕ) {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (lpBlockValid L) (lengthPrependedCbcMacFamily family) adversary n))
      (Game.WithinTimeAndQueries (encProd encBits encBits))
      (fun n r =>
        if L n < 2 ^ n then
          ε_prf n ((r.2 + 1) * (L n + 1)) +
            ((r.2 : ℝ≥0) + 1) ^ 2 * ((L n : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n) + (1 : ℝ≥0) / 2 ^ n
        else 1) :=
  fun n r adversary ⟨_, hq⟩ =>
    succWithin_lengthPrependedCbcMac_macSufCmaOn_queries hlen L hprf n r.2 adversary hq

/-- **Concrete `(t, q, ε)` `EUFCMA` bound for length-prepended CBC-MAC** against a query-bounded
PRF. -/
theorem succWithin_lengthPrependedCbcMac_macEufCmaOn_of_prfQueries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (L : ℕ → ℕ) {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macEufCmaGameOn (lpBlockValid L) (lengthPrependedCbcMacFamily family) adversary n))
      (Game.WithinTimeAndQueries (encProd encBits encBits))
      (fun n r =>
        if L n < 2 ^ n then
          ε_prf n ((r.2 + 1) * (L n + 1)) +
            ((r.2 : ℝ≥0) + 1) ^ 2 * ((L n : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n) + (1 : ℝ≥0) / 2 ^ n
        else 1) := by
  intro n r adversary hw
  dsimp only
  rw [← eval_macSufCmaGameOn_eq_macEufCmaGameOn]
  exact succWithin_lengthPrependedCbcMac_macSufCmaOn_of_prfQueries hlen L hprf n r adversary hw

/-- **Concrete `(t, q, ε)` reduction transfer for length-prepended CBC-MAC `macSufCmaGameOn`**
against a PRF assumed secure under `Game.WithinTimeAndQueries`. -/
theorem succProbability_macSufCmaGameOn_lengthPrependedCbcMac_le_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (L : ℕ → ℕ) {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (adversary : Forger) {n q t_red : ℕ}
    (hL : L n < 2 ^ n) (hq : (adversary n []).IsQueryBounded q)
    (ht : Game.WithinOracleTime encBool n t_red
      (lengthPrependedToPrfConcrete L (macToPrfOnDistinguisher (lpBlockValid L) id adversary))) :
    Game.succProbability
        (ProbComp.eval
          (macSufCmaGameOn (lpBlockValid L) (lengthPrependedCbcMacFamily family) adversary n)) ≤
      ε_prf n (t_red, (q + 1) * (L n + 1)) +
        ((q : ℝ≥0) + 1) ^ 2 * ((L n : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n) + (1 : ℝ≥0) / 2 ^ n := by
  have hmac := succProbability_macSufCmaGameOn_le (valid := lpBlockValid L)
    (fun key query _ => length_lengthPrependedCbcMacFamily hlen key query) adversary n
  have hprfBound := advantage_lengthPrependedCbcMac_le_of_withinTimeAndQueries hlen L hprf
    (macToPrfOnDistinguisher (lpBlockValid L) id adversary) hL
    (isQueryBounded_macToPrfOnDistinguisher (lpBlockValid L) id adversary hq) ht
  rw [Nat.cast_add, Nat.cast_one] at hprfBound
  exact hmac.trans (add_le_add hprfBound le_rfl)

/-- **Concrete `(t, q, ε)` `SUFCMA` transfer for `cbcFixedBlockMAC`** against a PRF assumed
secure under `Game.WithinTimeAndQueries`. -/
theorem succProbability_sufCmaGame_cbcFixedBlockMAC_le_of_withinTimeAndQueries
    (ℓ : ℕ → ℕ) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (adversary : Forger) {n q t_red : ℕ}
    (hn : 0 < n) (hpos : 0 < ℓ n) (hq : (adversary n []).IsQueryBounded q)
    (htq : Game.WithinTimeAndQueries encBool n (t_red, (q + 1) * ℓ n)
      (cbcFixedBlockMacToPrfDistinguisher ℓ adversary)) :
    Game.succProbability
        (ProbComp.eval ((cbcFixedBlockMAC ℓ hℓ family hpoly).sufCmaGame adversary n)) ≤
      ε_prf n (t_red, (q + 1) * ℓ n) +
        ((q : ℝ≥0) + 1) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) + (1 : ℝ≥0) / 2 ^ n :=
  (succProbability_sufCmaGame_cbcFixedBlockMAC_le ℓ hℓ hpoly hlen adversary hn hpos hq).trans
    (add_le_add (add_le_add (hprf n (t_red, (q + 1) * ℓ n) _ htq) le_rfl) le_rfl)

/-- **Concrete `(t, q, ε)` `EUFCMA` transfer for `cbcFixedBlockMAC`** against a PRF assumed
secure under `Game.WithinTimeAndQueries`. -/
theorem succProbability_eufCmaGame_cbcFixedBlockMAC_le_of_withinTimeAndQueries
    (ℓ : ℕ → ℕ) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (adversary : Forger) {n q t_red : ℕ}
    (hn : 0 < n) (hpos : 0 < ℓ n) (hq : (adversary n []).IsQueryBounded q)
    (htq : Game.WithinTimeAndQueries encBool n (t_red, (q + 1) * ℓ n)
      (cbcFixedBlockMacToPrfDistinguisher ℓ adversary)) :
    Game.succProbability
        (ProbComp.eval ((cbcFixedBlockMAC ℓ hℓ family hpoly).eufCmaGame adversary n)) ≤
      ε_prf n (t_red, (q + 1) * ℓ n) +
        ((q : ℝ≥0) + 1) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) + (1 : ℝ≥0) / 2 ^ n :=
  ((cbcFixedBlockMAC ℓ hℓ family hpoly).succProbability_eufCmaGame_le_sufCmaGame adversary n).trans
    (succProbability_sufCmaGame_cbcFixedBlockMAC_le_of_withinTimeAndQueries
      ℓ hℓ hpoly hlen hprf adversary hn hpos hq htq)

/-! ### Concrete non-vacuity via the `1`-query length-extension forger -/

/-- `cbcExtensionForger` makes at most `1` signing query. -/
theorem isQueryBounded_cbcExtensionForger (n : ℕ) : (cbcExtensionForger n []).IsQueryBounded 1 := by
  unfold cbcExtensionForger
  simp only [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

/-- `cbcExtensionForger` achieves success probability `1` against unmodified zero-IV CBC-MAC at
every positive security parameter `n ≥ 1`. -/
theorem succProbability_cbcExtensionForger_eq_one
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {n : ℕ} (hn : 0 < n) :
    Game.succProbability
        (ProbComp.eval
          (macSufCmaGameOn (lpBlockValid (fun _ => 2)) (cbcMacFamily family)
            cbcExtensionForger n)) = 1 := by
  rw [eval_macSufCmaGameOn_cbcMacFamily_cbcExtensionForger hlen hn]
  simp [Game.succProbability]

/-- Query-bounded non-vacuity: unmodified zero-IV CBC-MAC fails `Game.SuccWithin Game.WithinQueries`
for every concrete bound `ε` strictly below `1` at `q = 1`. -/
theorem not_succWithin_cbcMacFamily_queries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ε : ℕ → ℕ → ℝ≥0} (hn : ∃ n ≥ 1, ε n 1 < 1) :
    ¬ Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (lpBlockValid (fun _ => 2)) (cbcMacFamily family) adversary n))
      Game.WithinQueries ε := by
  intro hsec
  obtain ⟨n, hn, hlt⟩ := hn
  have hle1 := hsec n 1 cbcExtensionForger (isQueryBounded_cbcExtensionForger n)
  rw [succProbability_cbcExtensionForger_eq_one hlen hn] at hle1
  exact not_lt_of_ge hle1 hlt

/-- **Concrete `(t, q, ε)` non-vacuity separation**: unmodified zero-IV CBC-MAC on `2`-block
domains fails `Game.SuccWithin (Game.WithinTimeAndQueries (encProd encBits encBits))` for any
error surface `ε` that stays below `1` at `(T n, 1)` for polynomial `T`. -/
theorem not_succWithin_cbcMacFamily_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hnonVac : ∀ T : ℕ → ℕ, PolynomiallyBounded T → ∃ n ≥ 1, ε n (T n, 1) < 1) :
    ¬ Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (lpBlockValid (fun _ => 2)) (cbcMacFamily family) adversary n))
      (Game.WithinTimeAndQueries (encProd encBits encBits)) ε := by
  intro hsec
  obtain ⟨T₀, _, hT₀, _, hcomp, _⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTimeAndQueries.mp
      isOraclePPT_cbcExtensionForger
  obtain ⟨c, d, hle⟩ := hT₀.exists_le
  let T : ℕ → ℕ := fun n => c * (n + 1) ^ d
  have hT : PolynomiallyBounded T :=
    (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d)
  obtain ⟨n, hn, hlt⟩ := hnonVac T hT
  have ht : Game.WithinOracleTime (encProd encBits encBits) n (T n) cbcExtensionForger :=
    Game.withinOracleTime_iff.mpr ⟨T₀, by simpa [T] using hle (n, 0), hcomp⟩
  have hle1 := hsec n (T n, 1) cbcExtensionForger ⟨ht, isQueryBounded_cbcExtensionForger n⟩
  rw [succProbability_cbcExtensionForger_eq_one hlen hn] at hle1
  exact not_lt_of_ge hle1 hlt

/-! ### Asymptotic recovery from concrete `(t, q, ε)` PRF security -/

/-- Recover prefix-free basic CBC-MAC PRF security directly from concrete `(t, q, ε)` PRF
security. -/
theorem prefixFreePRF_cbcMac_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε_prf n (T n, Q n))) :
    PrefixFreePseudorandomFunctionOn (cbcBlockValid ℓ) id (cbcMacFamily family) :=
  PseudorandomFunction.prefixFreePRF_cbcMac
    { polyTime := hpoly
      length_eq := hlen
      secure := Game.Indistinguishable.of_timeAndQueryBounded _ hprf hneg } hℓ

/-- Recover fixed-block basic CBC-MAC PRF security directly from concrete `(t, q, ε)` PRF
security. -/
theorem prfOver_cbcMac_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hpos : ∀ n, 0 < ℓ n)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε_prf n (T n, Q n))) :
    PseudorandomFunctionOver (fun n => ℓ n * n) id (cbcMacFamily family) :=
  PseudorandomFunction.prfOver_cbcMac
    { polyTime := hpoly
      length_eq := hlen
      secure := Game.Indistinguishable.of_timeAndQueryBounded _ hprf hneg } hℓ hpos

/-- Recover variable-length length-prepended CBC-MAC PRF security directly from concrete `(t, q, ε)`
PRF security. -/
theorem prfOn_lengthPrependedCbcMac_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {L : ℕ → ℕ} (hL : ComputableInPolyTime L encUnary encUnary)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε_prf n (T n, Q n))) :
    PseudorandomFunctionOn (lpBlockValid L) id (lengthPrependedCbcMacFamily family) :=
  PseudorandomFunction.prfOn_lengthPrependedCbcMac
    { polyTime := hpoly
      length_eq := hlen
      secure := Game.Indistinguishable.of_timeAndQueryBounded _ hprf hneg } hL

/-- Recover variable-length length-prepended CBC-MAC `MACSUFCMAOn` security directly from concrete
`(t, q, ε)` PRF security. -/
theorem macSufCmaOn_lengthPrependedCbcMac_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {L : ℕ → ℕ} (hL : ComputableInPolyTime L encUnary encUnary)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε_prf n (T n, Q n))) :
    MACSUFCMAOn (lpBlockValid L) (lengthPrependedCbcMacFamily family) :=
  PseudorandomFunction.macSufCmaOn_lengthPrependedCbcMac
    { polyTime := hpoly
      length_eq := hlen
      secure := Game.Indistinguishable.of_timeAndQueryBounded _ hprf hneg } hL

/-- Recover variable-length length-prepended CBC-MAC `MACEUFCMAOn` security directly from concrete
`(t, q, ε)` PRF security. -/
theorem macEufCmaOn_lengthPrependedCbcMac_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {L : ℕ → ℕ} (hL : ComputableInPolyTime L encUnary encUnary)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε_prf n (T n, Q n))) :
    MACEUFCMAOn (lpBlockValid L) (lengthPrependedCbcMacFamily family) :=
  (macSufCmaOn_iff_macEufCmaOn _ _).mp
    (macSufCmaOn_lengthPrependedCbcMac_of_withinTimeAndQueries hpoly hlen hL hprf hneg)

/-- Recover `cbcFixedBlockMAC.SUFCMA` directly from concrete `(t, q, ε)` PRF security. -/
theorem sufCma_cbcFixedBlockMAC_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hpos : ∀ n, 0 < ℓ n)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε_prf n (T n, Q n))) :
    (cbcFixedBlockMAC ℓ hℓ family hpoly).SUFCMA :=
  PseudorandomFunction.sufCma_cbcFixedBlockMAC
    { polyTime := hpoly
      length_eq := hlen
      secure := Game.Indistinguishable.of_timeAndQueryBounded _ hprf hneg } hℓ hpos

/-- Recover `cbcFixedBlockMAC.EUFCMA` directly from concrete `(t, q, ε)` PRF security. -/
theorem eufCma_cbcFixedBlockMAC_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hpos : ∀ n, 0 < ℓ n)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε_prf n (T n, Q n))) :
    (cbcFixedBlockMAC ℓ hℓ family hpoly).EUFCMA :=
  (sufCma_cbcFixedBlockMAC_of_withinTimeAndQueries hpoly hlen hℓ hpos hprf hneg).eufCma

/-- Recover `lengthPrependedBlockMAC.SUFCMA` directly from concrete `(t, q, ε)` PRF security. -/
theorem sufCma_lengthPrependedBlockMAC_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {k : ℕ → ℕ} (hk : ComputableInPolyTime k encUnary encUnary)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε_prf n (T n, Q n))) :
    (lengthPrependedBlockMAC k hk family hpoly).SUFCMA :=
  PseudorandomFunction.sufCma_lengthPrependedBlockMAC
    { polyTime := hpoly
      length_eq := hlen
      secure := Game.Indistinguishable.of_timeAndQueryBounded _ hprf hneg } hk

/-- Recover `lengthPrependedBlockMAC.EUFCMA` directly from concrete `(t, q, ε)` PRF security. -/
theorem eufCma_lengthPrependedBlockMAC_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {k : ℕ → ℕ} (hk : ComputableInPolyTime k encUnary encUnary)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε_prf n (T n, Q n))) :
    (lengthPrependedBlockMAC k hk family hpoly).EUFCMA :=
  (sufCma_lengthPrependedBlockMAC_of_withinTimeAndQueries hpoly hlen hk hprf hneg).eufCma

end Cslib.Crypto
