/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BatchVerify.Scheme
public import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
public import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.Oracle.ReplayParameter
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
public import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime

/-!
# End-to-End Computational Security of Word-Level Batch Verification

This module establishes adaptive chosen-message existential unforgeability coupled with randomized
batch verification for the word-level Schnorr and shared-public-key BLS batch verifiers defined in
`CslibFrontier.Crypto.Computational.BatchVerify.Scheme`, with **zero new hardness assumptions** and
**zero uncertified reductions**.

For any uniform oracle-PPT batch forger `A` interacting adaptively with the signing and random
oracles and outputting a list of candidate entries:

1. **All entries canonical and individually valid (Case 1):** the reduction
   `batchToSingleSchnorrForger` (resp. `batchToSingleBLSForger`) resolves the batch random-oracle
   points, picks a uniform index `i < entries.length` via `ProbComp.sampleUniformInterval` (one
   dyadic attempt succeeds at each index with probability at least `(2 * entries.length)⁻¹`), and
   outputs `(entries[i].msg, entries[i].sig)`. Because `A` has polynomially bounded encoded output
   length `entries.length ≤ bound n`, this breaks single-signature native ROM EUF-CMA with at most
   polynomial loss `2 * bound n`, contradicting `DiscreteLog.eufCma_schnorrNativeROMScheme` (resp.
   `CoCDH.eufCma_blsNativeROMScheme`).
2. **Some entry non-canonical or individually invalid (Case 2):** the conditioned soundness bounds
   `eval_batchSchnorrCheck_small_le_inv`, `eval_batchSchnorrCheck_sampleExp_le_inv_q`, and
   `eval_batchBLSCheckShared_le_inv_q` bound batch false acceptance by `(2 ^ ℓ)⁻¹`,
   `q⁻¹ + entries.length / 2 ^ n`, and `q⁻¹ + entries.length / 2 ^ n` respectively (with `q⁻¹`
   negligible under `CoCDH` via `hCoCDH.cdh.negligible_inv_order`, and under `DiscreteLog` via
   `2 ^ width ≤ q`).

## Scope

* Adaptive chosen-message batch security in the shared classical random-oracle model for
  `batchVerifySchnorrWordSmall`, `batchVerifySchnorrWord`, and `batchVerifyBLSWordShared`, targeting
  the existing native schemes `PrimeOrderGroupFamily.schnorrNativeROMScheme` and
  `DecodablePairingGroupFamily.blsNativeROMScheme`.
* Same-public-key batch EUF-CMA for Schnorr (all batch entries claim the challenger's public key
  `pk`, with at least one fresh message); shared-public-key BLS shares `pk` across the whole batch.
* Arbitrary deterministic per-parameter group descriptions `description n` with polynomially bounded
  encoding lengths (randomized group-generation setups and distinct-key cross-user rogue-key
  aggregation are out of scope here).

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.batchSchnorrSmallGame`: adaptive batch EUF-CMA +
  small-exponent batch verification game for Schnorr.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.batchSchnorrGame`: adaptive batch EUF-CMA +
  `sampleExp` batch verification game for Schnorr.
* `Cslib.Crypto.DecodablePairingGroupFamily.batchBLSGame`: adaptive batch EUF-CMA + shared-PK
  `2`-pairing BLS batch verification game.
* `Cslib.Crypto.batchToSingleSchnorrForger`: uniform oracle-PPT reduction from Schnorr batch
  forgery to single-signature EUF-CMA.
* `Cslib.Crypto.batchToSingleBLSForger`: uniform oracle-PPT reduction from shared-PK BLS batch
  forgery to single-signature EUF-CMA.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.batchVerifySchnorrWordSmallSecure`: computational
  security of `batchVerifySchnorrWordSmall` from `DiscreteLog`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.batchVerifySchnorrWordSecure`: computational
  security of `batchVerifySchnorrWord` from `DiscreteLog`.
* `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.batchVerifyBLSWordSharedSecure`: computational
  security of `batchVerifyBLSWordShared` from `CoCDH`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 15.5.1 (BLS) and 19.2.2 (Schnorr).
* Historical background on small-exponent randomized batch verification: Bellare, Garay, and Rabin
  (1998) — cited for context only; no theorem-level equivalence with specific print bounds is
  claimed.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability OracleComp Protocols Protocols.ROMSignature
open _root_.Turing _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Shared PMF, logging, and random-oracle query helpers -/

private theorem pmf_bind_bool_le_mul_add {α : Type*} (μ : PMF α) (f g : α → PMF Bool)
    (C ε : ℝ≥0∞) (h : ∀ a ∈ μ.support, (f a) true ≤ C * (g a) true + ε) :
    (μ.bind f) true ≤ C * (μ.bind g) true + ε := by
  simp only [PMF.bind_apply]
  calc
    ∑' a, μ a * (f a) true
      ≤ ∑' a, (C * (μ a * (g a) true) + μ a * ε) := by
        refine tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ μ.support
        · calc
            μ a * (f a) true ≤ μ a * (C * (g a) true + ε) :=
              mul_le_mul_of_nonneg_left (h a ha) zero_le
            _ = C * (μ a * (g a) true) + μ a * ε := by ring
        · have h0 : μ a = 0 := (PMF.apply_eq_zero_iff μ a).mpr ha
          simp [h0]
    _ = C * (∑' a, μ a * (g a) true) + ε := by
        rw [tsum_add, ENNReal.tsum_mul_left,
          ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem succProbability_le_of_pmf_le {g₁ g₂ : Game} {C ε : ℝ≥0}
    (h : g₁ true ≤ (C : ℝ≥0∞) * g₂ true + (ε : ℝ≥0∞)) :
    Game.succProbability g₁ ≤ C * Game.succProbability g₂ + ε := by
  have hlt₁ : g₁ true ≠ ⊤ := ((PMF.coe_le_one g₁ true).trans_lt ENNReal.one_lt_top).ne
  have hlt₂ : g₂ true ≠ ⊤ := ((PMF.coe_le_one g₂ true).trans_lt ENNReal.one_lt_top).ne
  have h' : (Game.succProbability g₁ : ℝ≥0∞) ≤
      ((C * Game.succProbability g₂ + ε : ℝ≥0) : ℝ≥0∞) := by
    simp only [Game.succProbability, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_toNNReal hlt₁,
      ENNReal.coe_toNNReal hlt₂]
    exact h
  exact ENNReal.coe_le_coe.mp h'

private theorem half_div_nat_le_eval_sampleUniformInterval {m B i : ℕ}
    (hB : m ≤ B) (hi : i < m) :
    ((2 * B : ℕ) : ℝ≥0∞)⁻¹ ≤
      ProbComp.eval (Cslib.ProbComp.sampleUniformInterval m 1) (some i) := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have h1 := Cslib.ProbComp.le_eval_sampleUniformInterval_some hm 1 hi
  have hcast : ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ 1) / (m : ℕ)) = ((2 * m : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [show (1 - (1 / 2 : ℝ) ^ 1) / (m : ℝ) = ((2 * m : ℕ) : ℝ)⁻¹ by push_cast; ring]
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.mul_pos two_pos hm),
      ENNReal.ofReal_natCast]
  rw [hcast] at h1
  exact le_trans (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.mul_le_mul_left 2 hB)) h1

private theorem one_le_two_mul_bound_sampleUniformInterval_bind {Entry : Type}
    (entries : List Entry) (default : Entry) {bound : ℕ} (hlen : entries.length ≤ bound)
    (idx : Fin entries.length) (k : Entry → PMF Bool) (hk : (k entries[idx]) true = 1) :
    (1 : ℝ≥0∞) ≤ ((2 * bound : ℕ) : ℝ≥0∞) *
      ((ProbComp.eval (Cslib.ProbComp.sampleUniformInterval entries.length 1)).bind
        fun idxOpt => k (entries.getD (idxOpt.getD 0) default)) true := by
  have hsing : ((2 * bound : ℕ) : ℝ≥0∞)⁻¹ ≤
      ((ProbComp.eval (Cslib.ProbComp.sampleUniformInterval entries.length 1)).bind
        fun idxOpt => k (entries.getD (idxOpt.getD 0) default)) true := by
    refine (half_div_nat_le_eval_sampleUniformInterval hlen idx.isLt).trans ?_
    rw [PMF.bind_apply]
    have hget : entries.getD ((some idx.val).getD 0) default = entries[idx] := by
      simp [List.getD_eq_getElem?_getD]
    have hterm : ProbComp.eval (Cslib.ProbComp.sampleUniformInterval entries.length 1)
        (some idx.val) * (k (entries.getD ((some idx.val).getD 0) default)) true =
        ProbComp.eval (Cslib.ProbComp.sampleUniformInterval entries.length 1)
          (some idx.val) := by
      rw [hget, hk, mul_one]
    exact hterm.symm.trans_le (le_tsum (fun idxOpt =>
      ProbComp.eval (Cslib.ProbComp.sampleUniformInterval entries.length 1) idxOpt *
        (k (entries.getD (idxOpt.getD 0) default)) true) (some idx.val))
  have hmpos : 0 < 2 * bound :=
    Nat.mul_pos two_pos (Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt idx.isLt) hlen)
  have hmul := mul_le_mul_of_nonneg_left (a := ((2 * bound : ℕ) : ℝ≥0∞)) hsing zero_le
  rwa [ENNReal.mul_inv_cancel (a := ((2 * bound : ℕ) : ℝ≥0∞))
    (by exact_mod_cast hmpos.ne') (ENNReal.natCast_ne_top (2 * bound))] at hmul

private noncomputable def wordLoggedHandler {SK Digest : Type}
    [Fintype Digest] [Nonempty Digest]
    (digestEnc : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (sk : SK) :
    Bool × List Bool → StateT (List (List Bool × List Bool) × List (List Bool × Digest)) PMF
      (List Bool)
  | (false, msg), (pairs, cache) => do
    let coins ← scheme.signCoins sk msg
    let (sig, cache') ← (interpret (oracle Digest) (scheme.sign sk msg coins)).run cache
    return (sig, ((msg, sig) :: pairs, cache'))
  | (true, q), (pairs, cache) => do
    let (d, cache') ← (oracle Digest q).run cache
    return (digestEnc d, (pairs, cache'))

private theorem runWith_routeWordProgram_runLogged {SK Digest α : Type}
    [Fintype Digest] [Nonempty Digest]
    (digestEnc : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (sk : SK) (prog : FunctionOracleComp Bool α)
    (pairs : List (List Bool × List Bool)) (cache : List (List Bool × Digest)) :
    ProbOracleComp.runWith (forgerWorldImpl scheme sk)
      ((interpret
        (sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))) logSigning)
        (routeWordProgram digestEnc prog)).run pairs) cache =
      (ProbOracleComp.runWith (wordLoggedHandler digestEnc scheme sk) prog (pairs, cache)).map
        fun (a, st) => ((a, st.1), st.2) := by
  dsimp only [routeWordProgram]
  rw [interpret_interpret]
  have hcomb :
      (fun x : ℕ ⊕ Bool × List Bool =>
        interpret
          (sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            logSigning)
          (sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
            (fun request => liftOracleForger (wordQuery digestEnc request.1 request.2)) x)) =
        sumHandler
          (fun n => StateT.lift (ProbOracleComp.sample
            (spec := ForgerSpec (List Bool) (List Bool) (List Bool) Digest) (ProbComp.unifFin n)))
          (fun request : Bool × List Bool =>
            interpret logSigning (wordQuery digestEnc request.1 request.2)) := by
    funext x
    rcases x with n | ⟨op, word⟩
    · simp [sumHandler, ProbOracleComp.sample, ProbComp.unifFin]
    · dsimp only [sumHandler, liftOracleForger]
      rw [interpret_interpret]
      simp [ProbOracleComp.query, sumHandler]
  rw [hcomb, ProbOracleComp.runWith_run_interpret]
  refine congrArg (PMF.map fun x => ((x.1, x.2.1), x.2.2))
    (congrArg (fun h => ProbOracleComp.runWith h prog (pairs, cache))
      (funext fun q => funext fun ⟨p, c⟩ => ?_))
  rcases q with ⟨op, word⟩
  cases op with
  | false =>
    dsimp only [wordQuery]
    rw [OracleComp.interpret_query]
    dsimp only [StateT.run, logSigning]
    simp only [forgerWorldImpl, runWith_norm, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
    simp only [PMF.monad_bind_eq_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨sig, c'⟩ _ => ?_
    simp
  | true =>
    dsimp only [wordQuery]
    rw [OracleComp.interpret_map, OracleComp.interpret_query]
    dsimp only [Functor.map, StateT.map, StateT.run, logSigning]
    simp only [forgerWorldImpl, runWith_norm, pmf_norm, wordLoggedHandler]
    rfl

private theorem runWith_wordLogged_mapM_hash {SK Digest : Type}
    [Fintype Digest] [Nonempty Digest]
    (digestEnc : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (sk : SK) (qs : List (List Bool))
    (pairs : List (List Bool × List Bool)) (cache : List (List Bool × Digest)) :
    ProbOracleComp.runWith (wordLoggedHandler digestEnc scheme sk)
      (qs.mapM fun q => List.take 0 <$> ProbOracleComp.query (true, q)) (pairs, cache) =
      ((interpret (oracle Digest) (qs.mapM OracleComp.query)).run cache).map
        fun (ds, cache') => (ds.map (fun _ => ([] : List Bool)), (pairs, cache')) := by
  induction qs generalizing cache with
  | nil => simp [runWith_norm, pmf_norm]
  | cons q qs ih =>
    rw [List.mapM_cons]
    simp only [runWith_norm, pmf_norm]
    simp only [wordLoggedHandler, List.take_zero, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, List.mapM_cons,
      OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind, PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨d, c1⟩ _ => ?_
    simp only [ih c1, PMF.bind_map, Function.comp_def, OracleComp.interpret_pure,
      StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map]
    rfl

private noncomputable def sampleAndPickEntry {Entry : Type} (default : Entry)
    (msg sig : Entry → List Bool) (entries : List Entry) :
    FunctionOracleComp Bool (List Bool × List Bool) := do
  let idxOpt ← ProbOracleComp.sample (Cslib.ProbComp.sampleUniformInterval entries.length 1)
  let chosen := entries.getD (idxOpt.getD 0) default
  return (msg chosen, sig chosen)

private theorem isOraclePPTOn_sampleAndPickEntry {Entry : Type} (encEntry : Entry ↪ List Bool)
    (default : Entry) (msg sig : Entry → List Bool)
    (hmsg : ComputableInPolyTime msg encEntry encBits)
    (hsig : ComputableInPolyTime sig encEntry encBits) :
    IsOraclePPTOn (encList encEntry) (encProd encBits encBits)
      (sampleAndPickEntry default msg sig) := by
  let E := encList encEntry
  have hs0 : IsPPTOn E (encOption encUnary)
      (fun l => Cslib.ProbComp.sampleUniformInterval l.length 1) :=
    Cslib.Probability.isPPTOn_sampleUniformInterval
      (ComputableInPolyTime.length_list encEntry) (.const 1)
  have hch : ComputableInPolyTime
      (fun q : List Entry × Option ℕ => q.1.getD (q.2.getD 0) default)
      (encProd E (encOption encUnary)) encEntry :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.snd _ _) (.const 0)) default
  have hmap : IsPPTOn E (encProd encBits encBits) (fun l =>
      (fun idxOpt => let chosen := l.getD (idxOpt.getD 0) default; (msg chosen, sig chosen)) <$>
        Cslib.ProbComp.sampleUniformInterval l.length 1) :=
    hs0.map_with ((hmsg.comp hch).prod (hsig.comp hch))
  refine (hmap.isOraclePPTOn (Operation := Bool)).congr fun _ _ _ _ => ?_
  simp only [sampleAndPickEntry, runWith_norm, pmf_norm, PMF.map_comp, Function.comp_def]
  rfl

private noncomputable def queryAndPickEntry {Entry : Type} (default : Entry)
    (msg sig key : Entry → List Bool) (entries : List Entry) :
    FunctionOracleComp Bool (List Bool × List Bool) := do
  let _ ← entries.mapM fun e => List.take 0 <$> ProbOracleComp.query (true, key e)
  sampleAndPickEntry default msg sig entries

private theorem isOraclePPTOn_queryAndPickEntry {Entry : Type} (encEntry : Entry ↪ List Bool)
    (default : Entry) (msg sig key : Entry → List Bool)
    (hmsg : ComputableInPolyTime msg encEntry encBits)
    (hsig : ComputableInPolyTime sig encEntry encBits)
    (hkey : ComputableInPolyTime key encEntry encBits) :
    IsOraclePPTOn (encList encEntry) (encProd encBits encBits)
      (queryAndPickEntry default msg sig key) := by
  let E := encList encEntry
  have hkeys : ComputableInPolyTime (fun entries : List Entry => entries.map key)
      E (encList encBits) :=
    ComputableInPolyTime.mapWith (hkey.comp (ComputableInPolyTime.snd encBool encEntry))
      (ComputableInPolyTime.const true) (ComputableInPolyTime.id' (encIn := E))
  have hq0 : IsOraclePPTOn E (encList encBits)
      (fun entries => (entries.map key).mapM
        fun x => List.take 0 <$> ProbOracleComp.query (true, x)) :=
    IsOraclePPTOn.mapM_query_take true hkeys (.const 0)
  have hq : IsOraclePPTOn E (encList encBits)
      (fun entries : List Entry => entries.mapM fun e =>
        List.take 0 <$> ProbOracleComp.query (true, key e)) :=
    hq0.congr fun _ _ _ _ => by simp only [List.mapM_map, Function.comp_def]
  have hpick : IsOraclePPTOn (encProd E (encList encBits)) (encProd encBits encBits)
      (fun pair => sampleAndPickEntry default msg sig pair.1) :=
    (isOraclePPTOn_sampleAndPickEntry encEntry default msg sig hmsg hsig).preprocess
      (ComputableInPolyTime.fst _ _)
  refine (hq.keep_input.bind hpick).congr fun _ _ _ _ => ?_
  simp only [queryAndPickEntry, runWith_norm, pmf_norm, PMF.bind_map]

private theorem wordEufCmaGame_batchToSingle {Entry SK Digest : Type}
    [Fintype Digest] [Nonempty Digest]
    (digestEnc : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (default : Entry) (msg sig key : Entry → List Bool)
    (forger : List Bool → FunctionOracleComp Bool (List Entry)) :
    wordEufCmaGame digestEnc scheme
      (fun pk => forger pk >>= queryAndPickEntry default msg sig key) =
      scheme.keyGen.bind fun k =>
        (ProbOracleComp.runWith (wordLoggedHandler digestEnc scheme k.2) (forger k.1) ([], [])).bind
          fun (entries, pairs, cache) =>
            ((interpret (oracle Digest) ((entries.map key).mapM OracleComp.query)).run cache).bind
              fun (_, cache') =>
                (ProbComp.eval (Cslib.ProbComp.sampleUniformInterval entries.length 1)).bind
                  fun idxOpt =>
                    let chosen := entries.getD (idxOpt.getD 0) default
                    ((interpret (oracle Digest)
                      (scheme.verify k.1 (msg chosen) (sig chosen))).run cache').map
                        fun (verified, _) =>
                          verified && !(pairs.map Prod.fst).contains (msg chosen) := by
  simp only [wordEufCmaGame, worldGame, eval_world_worldRealize, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure]
  refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
  rw [runLoggedForger, runWith_routeWordProgram_runLogged]
  simp only [queryAndPickEntry, sampleAndPickEntry, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨entries, pairs, cache⟩ _ => ?_
  rw [show (fun e : Entry =>
        List.take 0 <$> ProbOracleComp.query
          (spec := fun _ : Bool × List Bool => List Bool) (true, key e)) =
      (fun x => List.take 0 <$> ProbOracleComp.query
        (spec := fun _ : Bool × List Bool => List Bool) (true, x)) ∘ key from rfl,
    ← List.mapM_map,
    runWith_wordLogged_mapM_hash digestEnc scheme k.2 (entries.map key) pairs cache, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨_, cache'⟩ _ => ?_
  simp only [runWith_norm, pmf_norm]
  rfl

private theorem list_mapM_oracle_lookup {Query Digest : Type} [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest]
    (qs : List Query) {cache cache' : List (Query × Digest)} {ds : List Digest}
    (h : (ds, cache') ∈
        ((interpret (oracle Digest) (qs.mapM OracleComp.query)).run cache).support) :
    ∃ hlen : ds.length = qs.length,
      ∀ i : Fin qs.length, cache'.lookup qs[i] = some ds[i.cast hlen.symm] := by
  induction qs generalizing cache ds with
  | nil =>
    simp only [List.mapM_nil, OracleComp.interpret_pure, StateT.run_pure,
      PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at h
    rcases Prod.mk.inj h with ⟨rfl, _⟩
    exact ⟨rfl, fun i => Fin.elim0 i⟩
  | cons q qs ih =>
    simp only [List.mapM_cons, OracleComp.interpret_bind, StateT.run_bind,
      PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨⟨d, c1⟩, hd, hrest⟩ := h
    simp only [OracleComp.interpret_pure, StateT.run_pure] at hrest
    obtain ⟨⟨ds', c2⟩, hds', hEq⟩ := hrest
    simp only [PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hEq
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    obtain ⟨hlen, hrestL⟩ := ih hds'
    refine ⟨by simp [hlen], fun i => ?_⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp only [OracleComp.interpret_query, oracle] at hd
      have hc1 : c1.lookup q = some d :=
        (RandomOracle.mem_support_memoize_lookup _ q hd).1
      have hmono :=
        (RandomOracle.mem_support_run_memoize_lookup _ (qs.mapM OracleComp.query) hds').1
      simpa using hmono q d hc1
    · simpa using hrestL j

private theorem runWith_mapM_query_take {Digest : Type} [Fintype Digest] [Nonempty Digest]
    (digestEnc : Digest ↪ List Bool) (limit : ℕ)
    (hlim : ∀ d : Digest, (digestEnc d).length ≤ limit)
    (qs : List (List Bool)) (cache : List (List Bool × Digest)) :
    ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st =>
        ((oracle Digest q.2).run st).map (Prod.map digestEnc id))
      (qs.mapM fun q => List.take limit <$> ProbOracleComp.query ((), q)) cache =
      ((interpret (oracle Digest) (qs.mapM OracleComp.query)).run cache).map
        fun (ds, cache') => (ds.map digestEnc, cache') := by
  induction qs generalizing cache with
  | nil => simp [runWith_norm, pmf_norm]
  | cons q qs ih =>
    rw [List.mapM_cons]
    simp only [runWith_norm, pmf_norm, List.mapM_cons, OracleComp.interpret_bind,
      OracleComp.interpret_query, StateT.run_bind, PMF.monad_bind_eq_bind, PMF.map_bind,
      PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨d, c1⟩ _ => ?_
    simp only [List.take_of_length_le (hlim d), ih c1, PMF.bind_map, OracleComp.interpret_pure,
      StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map]
    rfl

private theorem forger_entries_length_le {Entry : Type} (encEntry : Entry ↪ List Bool)
    {forger : ℕ → List Bool → FunctionOracleComp Bool (List Entry)}
    (hforger : IsOraclePPT (encList encEntry) forger)
    {keyPoly : ℕ → ℕ} (hkeyPoly : PolynomiallyBounded keyPoly)
    {Digest : ℕ → Type} [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)]
    {digestEnc : ∀ n, Digest n ↪ List Bool} {SK : Type}
    {scheme : ∀ n,
      ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n)}
    (hkeyLen : ∀ n keys, keys ∈ (scheme n).keyGen.support → keys.1.length ≤ keyPoly n) :
    ∃ bound : ℕ → ℕ, PolynomiallyBounded bound ∧
      ∀ n keys entries st,
        keys ∈ (scheme n).keyGen.support →
        (entries, st) ∈ (ProbOracleComp.runWith
          (wordLoggedHandler (digestEnc n) (scheme n) keys.2) (forger n keys.1) ([], [])).support →
        entries.length ≤ bound n := by
  obtain ⟨c, d, hlen⟩ := hforger.on.length_le
  refine ⟨fun n => c * (2 * n + keyPoly n + 2) ^ d,
    PolynomiallyBounded.const c |>.mul
      (((PolynomiallyBounded.const 2 |>.mul .id).add hkeyPoly |>.add (.const 2)).pow d),
    fun n keys entries st hk hsupp => ?_⟩
  have h1 := hlen (n, keys.1) _ (wordLoggedHandler (digestEnc n) (scheme n) keys.2)
    ([], []) st entries hsupp
  simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply] at h1
  have h2 := (length_le_length_encList encEntry entries).trans h1
  have hk2 := hkeyLen n keys hk
  exact h2.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))

/-! ### 1. Word-level Schnorr batch security (`DiscreteLog`) -/

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-- **Small-exponent word-level Schnorr batch EUF-CMA game**: the adversary adaptively queries the
native Schnorr signing oracle and shared random oracle, then outputs a batch of
`(pk, msg, sig)` entries. The adversary wins iff:
1. `batchVerifySchnorrWordSmall` accepts against the shared random oracle;
2. every entry uses the challenger's public key `pk`; and
3. at least one entry's message was never queried to the signing oracle. -/
noncomputable def batchSchnorrSmallGame (n : ℕ) (d : F.Desc) (m ℓ : ℕ)
    (forger : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) : Game := do
  let keys ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let ((entries, pairs), cache) ← ProbOracleComp.runWith
    (forgerWorldImpl (F.schnorrNativeROMScheme n d m) keys.2)
    (runLoggedForger (routeWordProgram (encBitString m) (forger keys.1))) []
  let (verified, _) ← ProbOracleComp.runWith
    (fun (q : Unit × List Bool) st =>
      ((oracle (BitString m) q.2).run st).map (Prod.map List.ofFn id))
    (F.batchVerifySchnorrWordSmall d m ℓ entries) cache
  return verified && entries.all (fun e => e.pk == keys.1) &&
    entries.any (fun e => !(pairs.map Prod.fst).contains e.msg)

/-- **Full-scalar word-level Schnorr batch EUF-CMA game**: identical to `batchSchnorrSmallGame`
except verification uses `batchVerifySchnorrWord` (`sampleExp n d` weights). -/
noncomputable def batchSchnorrGame (n : ℕ) (d : F.Desc) (m : ℕ)
    (forger : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) : Game := do
  let keys ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let ((entries, pairs), cache) ← ProbOracleComp.runWith
    (forgerWorldImpl (F.schnorrNativeROMScheme n d m) keys.2)
    (runLoggedForger (routeWordProgram (encBitString m) (forger keys.1))) []
  let (verified, _) ← ProbOracleComp.runWith
    (fun (q : Unit × List Bool) st =>
      ((oracle (BitString m) q.2).run st).map (Prod.map List.ofFn id))
    (F.batchVerifySchnorrWord n d m entries) cache
  return verified && entries.all (fun e => e.pk == keys.1) &&
    entries.any (fun e => !(pairs.map Prod.fst).contains e.msg)

end DecodablePrimeOrderGroupFamily

/-- Uniform oracle-PPT reduction turning any Schnorr batch forger into a single-signature EUF-CMA
forger: executes `forger n pk`, resolves every `(e.msg, R)` batch hash point into the shared
random-oracle cache, samples an index with one dyadic attempt of
`sampleUniformInterval entries.length 1`, and outputs that entry. -/
noncomputable def batchToSingleSchnorrForger
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry))
    (n : ℕ) (pk : List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let entries ← forger n pk
  let _ ← entries.mapM fun e =>
    List.take 0 <$> ProbOracleComp.query (true,
      encProd encBits encBits (e.msg, ((Decoder.bits.pair Decoder.bits).decode e.sig).1))
  let idxOpt ← ProbOracleComp.sample (Cslib.ProbComp.sampleUniformInterval entries.length 1)
  let chosen := entries.getD (idxOpt.getD 0) ⟨[], [], []⟩
  return (chosen.msg, chosen.sig)

private def schnorrBatchKey (e : WordSchnorrBatchEntry) : List Bool :=
  encProd encBits encBits (e.msg, ((Decoder.bits.pair Decoder.bits).decode e.sig).1)

/-- `batchToSingleSchnorrForger` preserves uniform strict oracle-PPT efficiency. -/
theorem isOraclePPT_batchToSingleSchnorrForger
    {forger : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)}
    (hforger : IsOraclePPT (encList encWordSchnorrBatchEntry) forger) :
    IsOraclePPT (encProd encBits encBits) (batchToSingleSchnorrForger forger) := by
  have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have hqp := isOraclePPTOn_queryAndPickEntry encWordSchnorrBatchEntry ⟨[], [], []⟩
    WordSchnorrBatchEntry.msg WordSchnorrBatchEntry.sig schnorrBatchKey
    (by fun_prop) (by fun_prop) (by unfold schnorrBatchKey; fun_prop)
  refine (hforger.on.bind hqp).congr fun _ _ _ _ => ?_
  dsimp only [batchToSingleSchnorrForger, queryAndPickEntry, sampleAndPickEntry, schnorrBatchKey]

private theorem batchSchnorrCore_le_wordEufCma (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ)
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry))
    (checkWeights : List WordSchnorrBatchEntry → List (List Bool) → ProbComp Bool)
    {bound : ℕ} {ε : ℝ≥0∞}
    (hbound : ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
      ∀ entries st, (entries, st) ∈ (ProbOracleComp.runWith
        (wordLoggedHandler (encBitString m) (F.schnorrNativeROMScheme n d m) keys.2)
        (forger n keys.1) ([], [])).support → entries.length ≤ bound)
    (hbad : ∀ (entries : List WordSchnorrBatchEntry) (cs : List (List Bool)),
      entries.length ≤ bound → ∀ hcs : cs.length = entries.length,
      (∃ i : Fin entries.length,
        F.isElem (d, entries[i].pk) = false ∨
        F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1) = false ∨
        F.schnorrSigVerifyBits (d, entries[i].pk, entries[i].msg,
          (Decoder.bits.pair Decoder.bits).decode entries[i].sig, cs[i.cast hcs.symm]) = false) →
      ProbComp.eval (checkWeights entries cs) true ≤ ε) :
    ((ProbComp.eval (F.schnorrSigKeyGen n d)).bind fun keys =>
      (ProbOracleComp.runWith
        (wordLoggedHandler (encBitString m) (F.schnorrNativeROMScheme n d m) keys.2)
        (forger n keys.1) ([], [])).bind fun (entries, pairs, cache) =>
        ((interpret (oracle (BitString m))
          ((entries.map schnorrBatchKey).mapM OracleComp.query)).run cache).bind
            fun (ds, _) =>
          (ProbComp.eval (checkWeights entries (ds.map List.ofFn))).map fun verified =>
            verified && entries.all (fun e => e.pk == keys.1) &&
              entries.any (fun e => !(pairs.map Prod.fst).contains e.msg)) true ≤
      ((2 * bound : ℕ) : ℝ≥0∞) *
        (wordEufCmaGame (encBitString m) (F.schnorrNativeROMScheme n d m)
          (batchToSingleSchnorrForger forger n)) true + ε := by
  have hsingle := wordEufCmaGame_batchToSingle (encBitString m) (F.schnorrNativeROMScheme n d m)
    ⟨[], [], []⟩ WordSchnorrBatchEntry.msg WordSchnorrBatchEntry.sig schnorrBatchKey (forger n)
  rw [show batchToSingleSchnorrForger forger n =
      fun pk => forger n pk >>=
        queryAndPickEntry ⟨[], [], []⟩ WordSchnorrBatchEntry.msg WordSchnorrBatchEntry.sig
          schnorrBatchKey from rfl, hsingle]
  refine pmf_bind_bool_le_mul_add _ _ _ _ _ fun keys hkeys => ?_
  refine pmf_bind_bool_le_mul_add _ _ _ _ _ fun ⟨entries, pairs, cache⟩ hent => ?_
  have hlenBound := hbound keys hkeys entries (pairs, cache) hent
  refine pmf_bind_bool_le_mul_add _ _ _ _ _ fun ⟨ds, cache'⟩ hds => ?_
  obtain ⟨hdsLen, hlookup⟩ := list_mapM_oracle_lookup (entries.map schnorrBatchKey) hds
  have hcsLen : (ds.map List.ofFn).length = entries.length := by simpa using hdsLen
  by_cases hpkAll : entries.all (fun e => e.pk == keys.1) = true
  · by_cases hfresh : entries.any (fun e => !(pairs.map Prod.fst).contains e.msg) = true
    · by_cases hall : ∀ i : Fin entries.length,
          F.isElem (d, entries[i].pk) = true ∧
          F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1) = true ∧
          F.schnorrSigVerifyBits (d, entries[i].pk, entries[i].msg,
            (Decoder.bits.pair Decoder.bits).decode entries[i].sig,
            (ds.map List.ofFn)[i.cast hcsLen.symm]) = true
      · obtain ⟨e₀, he₀Mem, he₀Fresh⟩ := List.any_eq_true.mp hfresh
        obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp he₀Mem
        let idx : Fin entries.length := ⟨i₀, hi₀⟩
        have hpk0 : entries[i₀].pk = keys.1 := by
          simpa using List.all_eq_true.mp hpkAll entries[idx] (List.getElem_mem idx.isLt)
        have hdsIdx : i₀ < ds.length := by rw [hdsLen, List.length_map]; exact hi₀
        have hver0 : F.schnorrSigVerifyBits (d, keys.1, entries[i₀].msg,
            (Decoder.bits.pair Decoder.bits).decode entries[i₀].sig,
            List.ofFn (ds[i₀]'hdsIdx)) = true := by
          simpa [idx, hpk0, Fin.getElem_fin, List.getElem_map] using (hall idx).2.2
        have hlook0 : @List.lookup (List Bool) (BitString m) instBEqOfDecidableEq
            (schnorrBatchKey entries[i₀]) cache' = some (ds[i₀]'hdsIdx) := by
          simpa [idx, List.getElem_map] using hlookup ⟨i₀, by simpa using hi₀⟩
        refine ((PMF.coe_le_one _ true).trans
          (one_le_two_mul_bound_sampleUniformInterval_bind entries ⟨[], [], []⟩ hlenBound idx
            (fun chosen => ((interpret (oracle (BitString m))
              ((F.schnorrNativeROMScheme n d m).verify keys.1 chosen.msg chosen.sig)).run
                cache').map fun (verified, _) =>
              verified && !(pairs.map Prod.fst).contains chosen.msg) ?_)).trans
          (le_add_right le_rfl)
        simp only [PrimeOrderGroupFamily.schnorrNativeROMScheme,
          PrimeOrderGroupFamily.schnorrEncodedROMScheme, OracleComp.interpret_map,
          OracleComp.interpret_query, StateT.run_map, idx, Fin.getElem_fin]
        change (PMF.map _ (_ <$> (oracle (BitString m) (schnorrBatchKey entries[i₀])).run
          cache')) true = 1
        rw [show (oracle (BitString m) (schnorrBatchKey entries[i₀])).run cache' =
          PMF.pure (ds[i₀]'hdsIdx, cache') from run_oracle_of_lookup_eq_some hlook0]
        simp [PMF.pure_map, hver0, show ¬ ∃ x, (entries[i₀].msg, x) ∈ pairs by simpa using he₀Fresh]
      · have hbad' : ∃ i : Fin entries.length,
            F.isElem (d, entries[i].pk) = false ∨
            F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1) = false ∨
            F.schnorrSigVerifyBits (d, entries[i].pk, entries[i].msg,
              (Decoder.bits.pair Decoder.bits).decode entries[i].sig,
              (ds.map List.ofFn)[i.cast hcsLen.symm]) = false := by
          simpa only [not_forall, not_and_or, Bool.not_eq_true] using hall
        refine (PMF.map_true_mono (ProbComp.eval (checkWeights entries (ds.map List.ofFn)))
          (F := id) fun _ _ hv =>
            (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hv).1).1).trans ?_
        rw [PMF.map_id]
        exact le_add_left (hbad entries (ds.map List.ofFn) hlenBound hcsLen hbad')
    · rw [Bool.eq_false_iff.mpr hfresh]; simp
  · rw [Bool.eq_false_iff.mpr hpkAll]; simp

private theorem batchSchnorrGame_eq_core_of_weights {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ)
    (sample : List WordSchnorrBatchEntry → ProbComp α) (toWeights : α → List ℕ)
    (forger : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) :
    ((ProbComp.eval (F.schnorrSigKeyGen n d)).bind fun keys =>
      (ProbOracleComp.runWith
        (forgerWorldImpl (F.schnorrNativeROMScheme n d m) keys.2)
        (runLoggedForger (routeWordProgram (encBitString m) (forger keys.1))) []).bind
          fun ((entries, pairs), cache) =>
        (ProbOracleComp.runWith
          (fun (q : Unit × List Bool) st =>
            ((oracle (BitString m) q.2).run st).map (Prod.map List.ofFn id))
          (do
            let cs ← entries.mapM fun e => List.take m <$> ProbOracleComp.query
              ((), encProd encBits encBits
                (e.msg, ((Decoder.bits.pair Decoder.bits).decode e.sig).1))
            let ws ← ProbOracleComp.sample (sample entries)
            return F.batchSchnorrCheck d entries cs (toWeights ws)) cache).bind
              fun (verified, _) =>
          PMF.pure (verified && entries.all (fun e => e.pk == keys.1) &&
            entries.any (fun e => !(pairs.map Prod.fst).contains e.msg))) =
      (ProbComp.eval (F.schnorrSigKeyGen n d)).bind fun keys =>
        (ProbOracleComp.runWith
          (wordLoggedHandler (encBitString m) (F.schnorrNativeROMScheme n d m) keys.2)
          (forger keys.1) ([], [])).bind fun (entries, pairs, cache) =>
          ((interpret (oracle (BitString m))
            ((entries.map schnorrBatchKey).mapM OracleComp.query)).run cache).bind
              fun (ds, _) =>
            (ProbComp.eval (do
              let ws ← sample entries
              return F.batchSchnorrCheck d entries (ds.map List.ofFn) (toWeights ws))).map
                fun verified =>
              verified && entries.all (fun e => e.pk == keys.1) &&
                entries.any (fun e => !(pairs.map Prod.fst).contains e.msg) := by
  refine PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
  rw [runLoggedForger, runWith_routeWordProgram_runLogged, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨entries, pairs, cache⟩ _ => ?_
  dsimp only [Function.comp_def]
  rw [ProbOracleComp.runWith_bind,
    show (fun e : WordSchnorrBatchEntry =>
        List.take m <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encProd encBits encBits
            (e.msg, ((Decoder.bits.pair Decoder.bits).decode e.sig).1))) =
      (fun x => List.take m <$> ProbOracleComp.query
        (spec := fun _ : Unit × List Bool => List Bool) ((), x)) ∘ schnorrBatchKey from rfl,
    ← List.mapM_map,
    show (List.ofFn : BitString m → List Bool) = ⇑(encBitString m) from rfl]
  rw [runWith_mapM_query_take (encBitString m) m (fun _ => by simp)
    (entries.map schnorrBatchKey) cache, PMF.bind_map, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨ds, cache'⟩ _ => ?_
  simp only [runWith_norm, pmf_norm]

private theorem batchSchnorrSmallGame_eq_core (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m ℓ : ℕ)
    (forger : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) :
    F.batchSchnorrSmallGame n d m ℓ forger =
      (ProbComp.eval (F.schnorrSigKeyGen n d)).bind fun keys =>
        (ProbOracleComp.runWith
          (wordLoggedHandler (encBitString m) (F.schnorrNativeROMScheme n d m) keys.2)
          (forger keys.1) ([], [])).bind fun (entries, pairs, cache) =>
          ((interpret (oracle (BitString m))
            ((entries.map schnorrBatchKey).mapM OracleComp.query)).run cache).bind
              fun (ds, _) =>
            (ProbComp.eval (do
              let wsBits ← OracleComp.replicate entries.length (BitString.sampleList ℓ)
              return F.batchSchnorrCheck d entries (ds.map List.ofFn)
                (wsBits.map ofBits))).map fun verified =>
              verified && entries.all (fun e => e.pk == keys.1) &&
                entries.any (fun e => !(pairs.map Prod.fst).contains e.msg) :=
  batchSchnorrGame_eq_core_of_weights F n d m
    (fun entries => OracleComp.replicate entries.length (BitString.sampleList ℓ))
    (List.map ofBits) forger

private theorem batchSchnorrGame_eq_core (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ)
    (forger : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) :
    F.batchSchnorrGame n d m forger =
      (ProbComp.eval (F.schnorrSigKeyGen n d)).bind fun keys =>
        (ProbOracleComp.runWith
          (wordLoggedHandler (encBitString m) (F.schnorrNativeROMScheme n d m) keys.2)
          (forger keys.1) ([], [])).bind fun (entries, pairs, cache) =>
          ((interpret (oracle (BitString m))
            ((entries.map schnorrBatchKey).mapM OracleComp.query)).run cache).bind
              fun (ds, _) =>
            (ProbComp.eval (do
              let ws ← OracleComp.replicate entries.length (F.sampleExp n d)
              return F.batchSchnorrCheck d entries (ds.map List.ofFn) ws)).map fun verified =>
              verified && entries.all (fun e => e.pk == keys.1) &&
                entries.any (fun e => !(pairs.map Prod.fst).contains e.msg) :=
  batchSchnorrGame_eq_core_of_weights F n d m
    (fun entries => OracleComp.replicate entries.length (F.sampleExp n d)) id forger

private theorem schnorr_keyGen_length_poly (F : DecodablePrimeOrderGroupFamily)
    {description : ℕ → F.Desc}
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length) :
    ∃ keyPoly : ℕ → ℕ, PolynomiallyBounded keyPoly ∧
      ∀ n keys, keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n (description n))).support →
        keys.1.length ≤ keyPoly n := by
  obtain ⟨genC, genD, hgenLength⟩ := F.isPPTOn_schnorrSigKeyGen.length_le
  obtain ⟨cD, kD, hcD⟩ := polynomiallyBounded_iff_le.mp hdescription
  refine ⟨fun n => genC * (2 * n + cD * (n + 1) ^ kD + 2) ^ genD,
    PolynomiallyBounded.const genC |>.mul
      ((((PolynomiallyBounded.const 2).mul .id).add
        ((PolynomiallyBounded.const cD).mul
          ((PolynomiallyBounded.id.add (.const 1)).pow kD))).add (.const 2) |>.pow genD),
    fun n keys hk => ?_⟩
  have h1 := (length_le_encProd_left encBits encBits keys).trans
    (hgenLength (n, description n) keys hk)
  simp only [length_encProd, encUnary_apply, List.length_replicate] at h1
  have hd := hcD n
  exact h1.trans (Nat.mul_le_mul_left genC (Nat.pow_le_pow_left (by omega) genD))

/-- **Asymptotic adaptive EUF-CMA security of small-exponent word-level Schnorr batch
verification (`batchVerifySchnorrWordSmall`) under `DiscreteLog`**. -/
theorem PrimeOrderGroupFamily.DiscreteLog.batchVerifySchnorrWordSmallSecure
    (F : DecodablePrimeOrderGroupFamily) {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width weightBits : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    (hweight : Negligible fun n => (1 / 2 ^ weightBits n : ℝ≥0))
    (hℓq : ∀ n, 2 ^ weightBits n ≤ F.order (description n))
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry))
    (hforger : IsOraclePPT (encList encWordSchnorrBatchEntry) forger) :
    Negligible fun n =>
      Game.succProbability
        (F.batchSchnorrSmallGame n (description n) (width n) (weightBits n) (forger n)) := by
  have hsingle := PrimeOrderGroupFamily.DiscreteLog.eufCma_schnorrNativeROMScheme
    hDL hdescription hwidth hwq hchallenge
  have hsingNeg := hsingle.negligible (batchToSingleSchnorrForger forger)
    (isOraclePPT_batchToSingleSchnorrForger hforger)
  obtain ⟨keyPoly, hkeyPoly, hkeyLen⟩ := schnorr_keyGen_length_poly F hdescription
  obtain ⟨bound, hboundPoly, hboundEntries⟩ := forger_entries_length_le encWordSchnorrBatchEntry
    hforger hkeyPoly (scheme := fun n => F.schnorrNativeROMScheme n (description n) (width n))
    (digestEnc := fun n => encBitString (width n)) hkeyLen
  have hmul : Negligible fun n =>
      ((2 * bound n : ℕ) : ℝ≥0) * Game.succProbability
        (wordEufCmaGame (encBitString (width n))
          (F.schnorrNativeROMScheme n (description n) (width n))
          (batchToSingleSchnorrForger forger n)) :=
    hsingNeg.polynomiallyBounded_mul ((PolynomiallyBounded.const 2).mul hboundPoly)
  refine negligible_of_le (hmul.add hweight) fun n => ?_
  refine succProbability_le_of_pmf_le ?_
  rw [batchSchnorrSmallGame_eq_core]
  have hres := batchSchnorrCore_le_wordEufCma F n (description n) (width n) forger
    (fun entries cs => do
      let wsBits ← OracleComp.replicate entries.length (BitString.sampleList (weightBits n))
      return F.batchSchnorrCheck (description n) entries cs (wsBits.map ofBits))
    (bound := bound n) (ε := ((1 / 2 ^ weightBits n : ℝ≥0) : ℝ≥0∞))
    (fun keys hk entries st hent => hboundEntries n keys entries st hk hent)
    (fun entries cs _ hcs hbad => by
      have hev := F.eval_batchSchnorrCheck_small_le_inv (description n) (hℓq n) entries cs hcs hbad
      simpa [ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp, one_div] using hev)
  simpa [one_div] using hres

/-- **Asymptotic adaptive EUF-CMA security of full-scalar word-level Schnorr batch verification
(`batchVerifySchnorrWord`) under `DiscreteLog`**. -/
theorem PrimeOrderGroupFamily.DiscreteLog.batchVerifySchnorrWordSecure
    (F : DecodablePrimeOrderGroupFamily) {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry))
    (hforger : IsOraclePPT (encList encWordSchnorrBatchEntry) forger) :
    Negligible fun n =>
      Game.succProbability
        (F.batchSchnorrGame n (description n) (width n) (forger n)) := by
  have hsingle := PrimeOrderGroupFamily.DiscreteLog.eufCma_schnorrNativeROMScheme
    hDL hdescription hwidth hwq hchallenge
  have hsingNeg := hsingle.negligible (batchToSingleSchnorrForger forger)
    (isOraclePPT_batchToSingleSchnorrForger hforger)
  obtain ⟨keyPoly, hkeyPoly, hkeyLen⟩ := schnorr_keyGen_length_poly F hdescription
  obtain ⟨bound, hboundPoly, hboundEntries⟩ := forger_entries_length_le encWordSchnorrBatchEntry
    hforger hkeyPoly (scheme := fun n => F.schnorrNativeROMScheme n (description n) (width n))
    (digestEnc := fun n => encBitString (width n)) hkeyLen
  have hmul : Negligible fun n =>
      ((2 * bound n : ℕ) : ℝ≥0) * Game.succProbability
        (wordEufCmaGame (encBitString (width n))
          (F.schnorrNativeROMScheme n (description n) (width n))
          (batchToSingleSchnorrForger forger n)) :=
    hsingNeg.polynomiallyBounded_mul ((PolynomiallyBounded.const 2).mul hboundPoly)
  have hdiv : Negligible fun n => (bound n : ℝ≥0) / 2 ^ n :=
    Negligible.polynomiallyBounded_div hboundPoly negligible_inv_two_pow
  refine negligible_of_le ((hmul.add hchallenge).add hdiv) fun n => ?_
  dsimp only [Pi.add_apply]
  rw [add_assoc]
  refine succProbability_le_of_pmf_le ?_
  rw [batchSchnorrGame_eq_core]
  have hinvq : (F.order (description n) : ℝ≥0∞)⁻¹ ≤ ((1 / 2 ^ width n : ℝ≥0) : ℝ≥0∞) := by
    simpa [one_div] using ENNReal.inv_le_inv.mpr (by exact_mod_cast hwq n)
  have hres := batchSchnorrCore_le_wordEufCma F n (description n) (width n) forger
    (fun entries cs => do
      let ws ← OracleComp.replicate entries.length (F.sampleExp n (description n))
      return F.batchSchnorrCheck (description n) entries cs ws)
    (bound := bound n)
    (ε := ((1 / 2 ^ width n : ℝ≥0) : ℝ≥0∞) + (((bound n : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞))
    (fun keys hk entries st hent => hboundEntries n keys entries st hk hent)
    (fun entries cs hlen hcs hbad => by
      have hev := F.eval_batchSchnorrCheck_sampleExp_le_inv_q n (description n) entries cs hcs hbad
      have hlen' : (((entries.length : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) ≤
          (((bound n : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
        exact_mod_cast div_le_div_of_nonneg_right (Nat.cast_le.mpr hlen) (by positivity)
      calc
        ProbComp.eval (do
          let ws ← OracleComp.replicate entries.length (F.sampleExp n (description n))
          return F.batchSchnorrCheck (description n) entries cs ws) true
          ≤ (F.order (description n) : ℝ≥0∞)⁻¹ +
              (((entries.length : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
            simpa [ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
              PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp] using hev
        _ ≤ ((1 / 2 ^ width n : ℝ≥0) : ℝ≥0∞) + (((bound n : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) :=
            add_le_add hinvq hlen')
  simpa [add_assoc, ENNReal.coe_add] using hres

/-! ### 2. Word-level shared-PK BLS batch security (`CoCDH`) -/

namespace DecodablePairingGroupFamily

variable (P : DecodablePairingGroupFamily)

/-- **Shared-public-key word-level BLS batch EUF-CMA game**: the adversary adaptively queries the
native BLS signing oracle and shared `G₀` random oracle, then outputs a batch of
`(msg, sig)` entries under the challenger's public key `pk`. -/
noncomputable def batchBLSGame (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (limit : ℕ)
    (forger : List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry)) : Game := do
  let keys ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
  let ((entries, pairs), cache) ← ProbOracleComp.runWith
    (forgerWorldImpl (P.blsNativeROMScheme n d) keys.2)
    (runLoggedForger
      (routeWordProgram ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (forger keys.1)))
    []
  let (verified, _) ← ProbOracleComp.runWith
    (fun (q : Unit × List Bool) st =>
      ((oracle (P.G₀.Carrier d) q.2).run st).map (Prod.map (P.G₀.encode d) id))
    (P.batchVerifyBLSWordShared n d limit keys.1 entries) cache
  return verified && entries.any (fun e => !(pairs.map Prod.fst).contains e.msg)

end DecodablePairingGroupFamily

/-- Uniform oracle-PPT reduction turning any shared-PK BLS batch forger into a single-signature
EUF-CMA forger. -/
noncomputable def batchToSingleBLSForger
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry))
    (n : ℕ) (pk : List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let entries ← forger n pk
  let _ ← entries.mapM fun e => List.take 0 <$> ProbOracleComp.query (true, e.msg)
  let idxOpt ← ProbOracleComp.sample (Cslib.ProbComp.sampleUniformInterval entries.length 1)
  let chosen := entries.getD (idxOpt.getD 0) ⟨[], []⟩
  return (chosen.msg, chosen.sig)

/-- `batchToSingleBLSForger` preserves uniform strict oracle-PPT efficiency. -/
theorem isOraclePPT_batchToSingleBLSForger
    {forger : ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry)}
    (hforger : IsOraclePPT (encList encWordBLSBatchEntry) forger) :
    IsOraclePPT (encProd encBits encBits) (batchToSingleBLSForger forger) := by
  have hqp := isOraclePPTOn_queryAndPickEntry encWordBLSBatchEntry ⟨[], []⟩
    WordBLSBatchEntry.msg WordBLSBatchEntry.sig WordBLSBatchEntry.msg
    (by fun_prop) (by fun_prop) (by fun_prop)
  refine (hforger.on.bind hqp).congr fun _ _ _ _ => ?_
  dsimp only [batchToSingleBLSForger, queryAndPickEntry, sampleAndPickEntry]

private theorem batchBLSGame_eq_core (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] {limit : ℕ}
    (hlim : ∀ h : P.G₀.Carrier d, (P.G₀.encode d h).length ≤ limit)
    (forger : List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry)) :
    P.batchBLSGame n d limit forger =
      (ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)).bind fun keys =>
        (ProbOracleComp.runWith
          (wordLoggedHandler ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
            (P.blsNativeROMScheme n d) keys.2) (forger keys.1) ([], [])).bind
            fun (entries, pairs, cache) =>
          ((interpret (oracle (P.G₀.Carrier d))
            ((entries.map WordBLSBatchEntry.msg).mapM OracleComp.query)).run cache).bind
              fun (ds, _) =>
            (ProbComp.eval (do
              let ws ← OracleComp.replicate entries.length (P.G₀.sampleExp n d)
              return P.batchBLSCheckShared d keys.1 entries (ds.map (P.G₀.encode d)) ws)).map
                fun verified =>
              verified && entries.any (fun e => !(pairs.map Prod.fst).contains e.msg) := by
  simp only [DecodablePairingGroupFamily.batchBLSGame, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure]
  refine PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
  rw [runLoggedForger, runWith_routeWordProgram_runLogged, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨entries, pairs, cache⟩ _ => ?_
  dsimp only [DecodablePairingGroupFamily.batchVerifyBLSWordShared, Function.comp_def]
  rw [ProbOracleComp.runWith_bind,
    show (fun e : WordBLSBatchEntry =>
        List.take limit <$> ProbOracleComp.query
          (spec := fun _ : Unit × List Bool => List Bool) ((), e.msg)) =
      (fun x => List.take limit <$> ProbOracleComp.query
        (spec := fun _ : Unit × List Bool => List Bool) ((), x)) ∘ WordBLSBatchEntry.msg from rfl,
    ← List.mapM_map,
    show P.G₀.encode d =
      ⇑(⟨P.G₀.encode d, P.G₀.encode_injective d⟩ : P.G₀.Carrier d ↪ List Bool) from rfl]
  rw [runWith_mapM_query_take ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ limit hlim
    (entries.map WordBLSBatchEntry.msg) cache, PMF.bind_map, PMF.bind_bind]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨ds, cache'⟩ _ => ?_
  simp only [runWith_norm, pmf_norm]

private theorem batchBLSGame_le_wordEufCma (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] {limit : ℕ}
    (hlim : ∀ h : P.G₀.Carrier d, (P.G₀.encode d h).length ≤ limit)
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry)) {bound : ℕ}
    (hbound : ∀ keys ∈ (ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)).support,
      ∀ entries st, (entries, st) ∈ (ProbOracleComp.runWith
        (wordLoggedHandler ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
          (P.blsNativeROMScheme n d) keys.2) (forger n keys.1) ([], [])).support →
        entries.length ≤ bound) :
    (P.batchBLSGame n d limit (forger n)) true ≤
      ((2 * bound : ℕ) : ℝ≥0∞) *
        (wordEufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (P.blsNativeROMScheme n d)
          (batchToSingleBLSForger forger n)) true +
        ((P.G₀.order d : ℝ≥0∞)⁻¹ + (((bound : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have hsingle := wordEufCmaGame_batchToSingle ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    (P.blsNativeROMScheme n d) ⟨[], []⟩ WordBLSBatchEntry.msg WordBLSBatchEntry.sig
    WordBLSBatchEntry.msg (forger n)
  rw [batchBLSGame_eq_core P n d hlim (forger n),
    show batchToSingleBLSForger forger n =
      fun pk => forger n pk >>=
        queryAndPickEntry ⟨[], []⟩ WordBLSBatchEntry.msg WordBLSBatchEntry.sig
          WordBLSBatchEntry.msg from rfl, hsingle]
  refine pmf_bind_bool_le_mul_add _ _ _ _ _ fun keys hkeys => ?_
  have hpk := hkeys
  rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hpk
  dsimp only [PrimeOrderGroupFamily.Companion.toFamily] at hpk
  obtain ⟨α, _, hkeysEq⟩ := hpk
  let u : P.G₁.Carrier d := α • P.G₁.generator d
  have hu : P.G₁.encode d u = keys.1 := by simpa [u] using congrArg Prod.fst hkeysEq
  refine pmf_bind_bool_le_mul_add _ _ _ _ _ fun ⟨entries, pairs, cache⟩ hent => ?_
  have hlenBound := hbound keys hkeys entries (pairs, cache) hent
  refine pmf_bind_bool_le_mul_add _ _ _ _ _ fun ⟨ds, cache'⟩ hds => ?_
  obtain ⟨hdsLen, hlookup⟩ := list_mapM_oracle_lookup (entries.map WordBLSBatchEntry.msg) hds
  have hdsLen' : ds.length = entries.length := by simpa using hdsLen
  let hFn : Fin entries.length → P.G₀.Carrier d := fun i => ds[i.cast hdsLen'.symm]
  have hmapEq : ds.map (P.G₀.encode d) = List.ofFn fun i => P.G₀.encode d (hFn i) :=
    List.ext_getElem (by simp [hdsLen']) fun _ _ _ => by simp [hFn]
  by_cases hfresh : entries.any (fun e => !(pairs.map Prod.fst).contains e.msg) = true
  · by_cases hall : ∀ i : Fin entries.length,
        P.isElem₀ (d, entries[i].sig) = true ∧
        P.pairEncoded (d, P.G₀.encode d (hFn i), P.G₁.encode d u) =
          P.pairEncoded (d, entries[i].sig, P.G₁.encode d (P.G₁.generator d))
    · obtain ⟨e₀, he₀Mem, he₀Fresh⟩ := List.any_eq_true.mp hfresh
      obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp he₀Mem
      let idx : Fin entries.length := ⟨i₀, hi₀⟩
      have hlook0 : @List.lookup (List Bool) (P.G₀.Carrier d) instBEqOfDecidableEq
          entries[i₀].msg cache' = some (ds[i₀]'(by omega)) := by
        simpa [idx, List.getElem_map] using hlookup ⟨i₀, by simpa using hi₀⟩
      refine ((PMF.coe_le_one _ true).trans
        (one_le_two_mul_bound_sampleUniformInterval_bind entries ⟨[], []⟩ hlenBound idx
          (fun chosen => ((interpret (oracle (P.G₀.Carrier d))
            ((P.blsNativeROMScheme n d).verify keys.1 chosen.msg chosen.sig)).run cache').map
              fun (verified, _) => verified && !(pairs.map Prod.fst).contains chosen.msg) ?_)).trans
        (le_add_right le_rfl)
      simp only [DecodablePairingGroupFamily.blsNativeROMScheme, OracleComp.interpret_map,
        OracleComp.interpret_query, StateT.run_map, idx, Fin.getElem_fin]
      rw [show (oracle (P.G₀.Carrier d) entries[i₀].msg).run cache' =
        PMF.pure (ds[i₀]'(by omega), cache') from run_oracle_of_lookup_eq_some hlook0]
      simp [PMF.pure_map, show P.isElem₀ (d, entries[i₀].sig) = true from (hall idx).1,
        show P.pairEncoded (d, P.G₀.encode d (ds[i₀]'(by omega)), keys.1) =
          P.pairEncoded (d, entries[i₀].sig, P.G₁.encode d (P.G₁.generator d)) by
          simpa [idx, hu, hFn] using (hall idx).2,
        show ¬ ∃ x, (entries[i₀].msg, x) ∈ pairs by simpa using he₀Fresh]
    · have hbad' : ∃ i : Fin entries.length,
          P.isElem₀ (d, entries[i].sig) = false ∨
          P.pairEncoded (d, P.G₀.encode d (hFn i), P.G₁.encode d u) ≠
            P.pairEncoded (d, entries[i].sig, P.G₁.encode d (P.G₁.generator d)) := by
        simpa only [not_forall, not_and_or, Bool.not_eq_true] using hall
      have hcb' : (ProbComp.eval (do
          let ws ← OracleComp.replicate entries.length (P.G₀.sampleExp n d)
          return P.batchBLSCheckShared d keys.1 entries (ds.map (P.G₀.encode d)) ws)) true ≤
          (P.G₀.order d : ℝ≥0∞)⁻¹ + (((bound : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
        rw [← hu, hmapEq]
        have hev := P.eval_batchBLSCheckShared_le_inv_q n d u entries hFn hbad'
        have hlen' : (((entries.length : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) ≤
            (((bound : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
          exact_mod_cast div_le_div_of_nonneg_right (Nat.cast_le.mpr hlenBound) (by positivity)
        have hev' : (ProbComp.eval (do
            let ws ← OracleComp.replicate entries.length (P.G₀.sampleExp n d)
            return P.batchBLSCheckShared d (P.G₁.encode d u) entries
              (List.ofFn fun i => P.G₀.encode d (hFn i)) ws)) true ≤
            (P.G₀.order d : ℝ≥0∞)⁻¹ + (((entries.length : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
          simpa [ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
            PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp] using hev
        exact hev'.trans (add_le_add le_rfl hlen')
      refine (PMF.map_true_mono _ (F := id)
        fun _ _ hv => (Bool.and_eq_true _ _ |>.mp hv).1).trans ?_
      rw [PMF.map_id]
      exact le_add_left hcb'
  · rw [Bool.eq_false_iff.mpr hfresh]; simp

/-- **Asymptotic adaptive EUF-CMA security of shared-public-key word-level BLS batch verification
(`batchVerifyBLSWordShared`) under `CoCDH`**. -/
theorem PrimeOrderGroupFamily.CoCDH.batchVerifyBLSWordSharedSecure
    (P : DecodablePairingGroupFamily) {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    {limit : ℕ → ℕ}
    (hlim : ∀ n (h : P.G₀.Carrier (description n)),
      (P.G₀.encode (description n) h).length ≤ limit n)
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry))
    (hforger : IsOraclePPT (encList encWordBLSBatchEntry) forger) :
    Negligible fun n =>
      Game.succProbability (P.batchBLSGame n (description n) (limit n) (forger n)) := by
  have hsingle := PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme P hCoCDH hdescription
  have hsingNeg := hsingle.negligible (batchToSingleBLSForger forger)
    (isOraclePPT_batchToSingleBLSForger hforger)
  have hinvOrder := hCoCDH.cdh.negligible_inv_order
  obtain ⟨c₁, k₁, hlen₁⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨c₂, k₂, hc₂⟩ := polynomiallyBounded_iff_le.mp hdescription
  obtain ⟨keyPoly, hkeyPoly, hkeyLen⟩ :
      ∃ keyPoly : ℕ → ℕ, PolynomiallyBounded keyPoly ∧
        ∀ n keys,
          keys ∈ (ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n (description n))).support →
          keys.1.length ≤ keyPoly n := by
    refine ⟨fun n => c₁ * (c₂ * (n + 1) ^ k₂ + 1) ^ k₁,
      PolynomiallyBounded.const c₁ |>.mul
        ((PolynomiallyBounded.const c₂ |>.mul
          ((PolynomiallyBounded.id.add (.const 1)).pow k₂)).add (.const 1) |>.pow k₁),
      fun n keys hk => ?_⟩
    rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hk
    dsimp only [PrimeOrderGroupFamily.Companion.toFamily] at hk
    obtain ⟨α, _, rfl⟩ := hk
    exact (hlen₁ (description n) (α • P.G₁.generator (description n))).trans
      (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (Nat.add_le_add_right (hc₂ n) 1) k₁))
  obtain ⟨bound, hboundPoly, hboundEntries⟩ := forger_entries_length_le encWordBLSBatchEntry
    hforger hkeyPoly (scheme := fun n => P.blsNativeROMScheme n (description n))
    (digestEnc := fun n => ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩) hkeyLen
  have hmul : Negligible fun n =>
      ((2 * bound n : ℕ) : ℝ≥0) * Game.succProbability
        (wordEufCmaGame ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩
          (P.blsNativeROMScheme n (description n))
          (batchToSingleBLSForger forger n)) :=
    hsingNeg.polynomiallyBounded_mul ((PolynomiallyBounded.const 2).mul hboundPoly)
  have hdiv : Negligible fun n => (bound n : ℝ≥0) / 2 ^ n :=
    Negligible.polynomiallyBounded_div hboundPoly negligible_inv_two_pow
  refine negligible_of_le ((hmul.add hinvOrder).add hdiv) fun n => ?_
  dsimp only [Pi.add_apply]
  rw [add_assoc]
  refine succProbability_le_of_pmf_le ?_
  have hres := batchBLSGame_le_wordEufCma P n (description n) (hlim n) forger
    (fun keys hk entries st hent => hboundEntries n keys entries st hk hent)
  simpa [ENNReal.coe_add, ENNReal.coe_inv
    (show (P.G₀.order (description n) : ℝ≥0) ≠ 0 from
      Nat.cast_ne_zero.mpr (P.G₀.prime_order (description n)).ne_zero)] using hres

end Cslib.Crypto
