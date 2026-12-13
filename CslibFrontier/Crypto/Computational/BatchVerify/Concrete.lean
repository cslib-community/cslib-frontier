/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BatchVerify.Security
public import CslibFrontier.Crypto.Computational.SchnorrSignature.Concrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Batch-Verification Security Bounds, Machine Reductions, and Tightness Witnesses

Provides finite-budget concrete security reductions, halting-machine realization transfers,
end-to-end concrete Discrete-Logarithm bounds, and `0`-query soundness tightness witnesses for the
word-level Schnorr and shared-public-key BLS batch verifiers in
`CslibFrontier.Crypto.Computational.BatchVerify.Security`:

* **Pointwise concrete batch-to-single reductions:** for any explicit batch-length cap `bound` on
  supported forger runs against `wordLoggedHandler`, `succProbability_batchSchnorrSmallGame_le`,
  `succProbability_batchSchnorrGame_le`, and `succProbability_batchBLSGame_le` bound batch EUF-CMA
  success by `(2 * bound) * singleEUF + ε_sound`, where `ε_sound` is `(F.order d)⁻¹ + (2 ^ ℓ)⁻¹`
  (small-exponent Schnorr), `(F.order d)⁻¹ + bound / 2 ^ n` (full-scalar Schnorr), or
  `(P.G₀.order d)⁻¹ + bound / 2 ^ n` (shared-PK BLS).
* **Resource preservation and `Game.SuccWithin` transfers:**
  `isQueryBounded_batchToSingleSchnorrForger` and `isQueryBounded_batchToSingleBLSForger` track
  `q ↦ q + bound` queries; `batchSchnorrSmall_succWithin_of_wordEufCma`,
  `batchSchnorr_succWithin_of_wordEufCma`, and `batchBLS_succWithin_of_wordEufCma` lift arbitrary
  `Game.SuccWithin` single-signature EUF-CMA bounds via `Game.SuccWithin.of_reduction`.
* **End-to-end concrete Schnorr batch → DiscreteLog reductions:**
  `exists_batchSchnorrSmall_concreteDiscreteLogReduction`,
  `exists_batchSchnorrSmall_uniformConcreteDiscreteLogReduction`,
  `exists_batchSchnorr_concreteDiscreteLogReduction`, and
  `exists_batchSchnorr_uniformConcreteDiscreteLogReduction` compile a batch forger's `MultiTapePTM`
  with `batchToSingleSchnorrForger` into a single `MultiTapePTM` and plug directly into
  `SchnorrSignature.Concrete` (`schnorrConcreteForkingAdversary`, `schnorrConcreteError`).
* **Unconditional `0`-query sharpness & `Game.SuccWithin` refutations:** `batchSchnorrZeroSigForger`
  and `batchBLSZeroSigForger` make `0` external queries and establish concrete lower bounds
  `(2 ^ ℓ)⁻¹` (small-exponent Schnorr), `(F.order d)⁻¹ - 1 / 2 ^ n` (full-scalar Schnorr), and
  `(P.G₀.order d)⁻¹ - 1 / 2 ^ n` (shared-PK BLS), refuting any `Game.SuccWithin` claim strictly
  below those soundness floors over arbitrary admitting resource predicates.

## Main definitions

* `Cslib.Crypto.batchSchnorrZeroSigForger`: `0`-query constant all-zero-signature Schnorr batch
  forger.
* `Cslib.Crypto.batchBLSZeroSigForger`: `0`-query constant zero-signature shared-PK BLS batch
  forger.

## Main results

* `Cslib.Crypto.isQueryBounded_batchToSingleSchnorrForger`,
  `Cslib.Crypto.isQueryBounded_batchToSingleBLSForger`: explicit `q + bound` query accounting.
* `DecodablePrimeOrderGroupFamily.succProbability_batchSchnorrSmallGame_le`,
  `DecodablePrimeOrderGroupFamily.succProbability_batchSchnorrGame_le`,
  `DecodablePairingGroupFamily.succProbability_batchBLSGame_le`: pointwise concrete
  batch-to-single reductions.
* `DecodablePrimeOrderGroupFamily.batchSchnorrSmall_succWithin_of_wordEufCma`,
  `DecodablePrimeOrderGroupFamily.batchSchnorr_succWithin_of_wordEufCma`,
  `DecodablePairingGroupFamily.batchBLS_succWithin_of_wordEufCma`: concrete
  `Game.SuccWithin` reduction transfers.
* `DecodablePrimeOrderGroupFamily.exists_batchSchnorrSmall_concreteDiscreteLogReduction`,
  `DecodablePrimeOrderGroupFamily.exists_batchSchnorrSmall_uniformConcreteDiscreteLogReduction`,
  `DecodablePrimeOrderGroupFamily.exists_batchSchnorr_concreteDiscreteLogReduction`,
  `DecodablePrimeOrderGroupFamily.exists_batchSchnorr_uniformConcreteDiscreteLogReduction`:
  end-to-end concrete `(t, q, ε)` reductions to `PrimeOrderGroupFamily.discreteLogGame`.
* `DecodablePrimeOrderGroupFamily.inv_pow_le_succProbability_batchSchnorrSmallGame_zeroSig`,
  `DecodablePrimeOrderGroupFamily.not_batchSchnorrSmall_succWithin_of_lt`,
  `DecodablePrimeOrderGroupFamily.inv_order_sub_le_succProbability_batchSchnorrGame_zeroSig`,
  `DecodablePrimeOrderGroupFamily.not_batchSchnorr_succWithin_of_lt`,
  `DecodablePairingGroupFamily.inv_order_sub_le_succProbability_batchBLSGame_zeroSig`,
  `DecodablePairingGroupFamily.not_batchBLS_succWithin_of_lt`: unconditional
  `0`-query soundness lower bounds and `Game.SuccWithin` refutations.

## Scope

* Concrete machine-time reductions (`ComputesOracleInTime`, `MultiTapePTM.runOracle`) inherit the
  standard resource-model note from `CslibFrontier.Crypto.Computational.SchnorrSignature.Concrete`
  and `CslibFrontier.Crypto.Game.Concrete` (`#5285`: halting step counts without finite-control
  size bounds); query-budget and `0`-query soundness lower bounds are unconditional.
* Asymptotic `Negligible` EUF-CMA theorems remain in
  `CslibFrontier.Crypto.Computational.BatchVerify.Security`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]
  (BLS and Schnorr).
* M. Bellare, J. A. Garay, and T. Rabin, *Fast Batch Verification for Modular Exponentiation and
  Digital Signatures*, EUROCRYPT 1998 (background motivation).
-/

public section

namespace Cslib.Crypto

open Probability OracleComp Protocols Protocols.ROMSignature
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Shared decoders, query accounting, and machine compilation -/

section SharedHelpers

private def decWordSchnorrBatchEntry : Decoder encWordSchnorrBatchEntry :=
  (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).map
    (fun p => ⟨p.1, p.2.1, p.2.2⟩) (fun e => (e.pk, e.msg, e.sig))
    (fun _ => rfl) (fun _ => rfl)

private theorem isQueryBounded_bind_of_runWith_length_le {Entry α : Type}
    {p : FunctionOracleComp Bool (List Entry)} {k : List Entry → FunctionOracleComp Bool α}
    {q bound : ℕ}
    (hp : p.IsQueryBounded q)
    (hlen : ∀ (State : Type) (oracle : Bool × List Bool → StateT State PMF (List Bool))
      (s s' : State) (entries : List Entry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle p s).support → entries.length ≤ bound)
    (hk : ∀ entries : List Entry, (k entries).IsQueryBounded entries.length) :
    (p >>= k).IsQueryBounded (q + bound) := by
  refine ProbOracleComp.isQueryBounded_of_length_transcript_le
    fun TState toracle ts ts' res tr hmem => ?_
  rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem
  obtain ⟨⟨entries, ts₁, tr₁⟩, h1, h2⟩ := hmem
  change (res, ts', tr) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript toracle) (k entries)
    (ts₁, tr₁)).support at h2
  rw [ProbOracleComp.run_interpret_withTranscript_append, PMF.mem_support_map_iff] at h2
  obtain ⟨⟨res', ts₂, tr₂⟩, h2', hEq⟩ := h2
  rcases Prod.mk.inj hEq with ⟨_, hst⟩
  rcases Prod.mk.inj hst with ⟨_, htr⟩
  have hlenE : entries.length ≤ bound :=
    hlen (TState × _) (OracleComp.withTranscript toracle) (ts, []) (ts₁, tr₁) entries h1
  have htr1 : tr₁.length ≤ q := hp.length_transcript_le toracle h1
  have htr2 : tr₂.length ≤ entries.length := (hk entries).length_transcript_le toracle h2'
  rw [← htr, List.length_append]
  omega

private theorem isQueryBounded_queryPick {Entry : Type} (default : Entry)
    (msg sig key : Entry → List Bool) (entries : List Entry) :
    (do
      let _ ← entries.mapM fun e => List.take 0 <$> ProbOracleComp.query (true, key e)
      let idxOpt ← ProbOracleComp.sample (Cslib.ProbComp.sampleUniformInterval entries.length 1)
      let chosen := entries.getD (idxOpt.getD 0) default
      return (msg chosen, sig chosen) :
      FunctionOracleComp Bool (List Bool × List Bool)).IsQueryBounded entries.length := by
  have hmap : (entries.mapM fun e =>
      List.take 0 <$> ProbOracleComp.query
        (spec := fun _ : Bool × List Bool => List Bool) (true, key e)).IsQueryBounded
      entries.length := by
    induction entries with
    | nil => exact .pure [] 0
    | cons e es ih =>
      rw [List.mapM_cons]
      have h1 : (List.take 0 <$> ProbOracleComp.query
          (spec := fun _ : Bool × List Bool => List Bool) (true, key e)).IsQueryBounded 1 :=
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
      exact (h1.bind fun _ => ih.bind fun _ => .pure _ 0).mono (by
        simp only [List.length_cons]
        omega)
  exact hmap.bind fun _ => (ProbOracleComp.IsQueryBounded.sample _).bind fun _ => .pure _ 0

/-- `batchToSingleSchnorrForger` adds at most `bound` external random-oracle queries whenever
every supported run of `forger n pk` outputs at most `bound` batch entries. -/
theorem isQueryBounded_batchToSingleSchnorrForger
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry))
    {n : ℕ} {pk : List Bool} {q bound : ℕ}
    (hq : (forger n pk).IsQueryBounded q)
    (hlen : ∀ (State : Type) (oracle : Bool × List Bool → StateT State PMF (List Bool))
      (s s' : State) (entries : List WordSchnorrBatchEntry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle (forger n pk) s).support →
        entries.length ≤ bound) :
    (batchToSingleSchnorrForger forger n pk).IsQueryBounded (q + bound) :=
  isQueryBounded_bind_of_runWith_length_le hq hlen
    (isQueryBounded_queryPick ⟨[], [], []⟩ WordSchnorrBatchEntry.msg WordSchnorrBatchEntry.sig
      WordSchnorrBatchEntry.hashKey)

/-- `batchToSingleBLSForger` adds at most `bound` external random-oracle queries whenever every
supported run of `forger n pk` outputs at most `bound` batch entries. -/
theorem isQueryBounded_batchToSingleBLSForger
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry))
    {n : ℕ} {pk : List Bool} {q bound : ℕ}
    (hq : (forger n pk).IsQueryBounded q)
    (hlen : ∀ (State : Type) (oracle : Bool × List Bool → StateT State PMF (List Bool))
      (s s' : State) (entries : List WordBLSBatchEntry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle (forger n pk) s).support →
        entries.length ≤ bound) :
    (batchToSingleBLSForger forger n pk).IsQueryBounded (q + bound) :=
  isQueryBounded_bind_of_runWith_length_le hq hlen
    (isQueryBounded_queryPick ⟨[], []⟩ WordBLSBatchEntry.msg WordBLSBatchEntry.sig
      WordBLSBatchEntry.msg)

/-- Any program realized by `machine.runOracle clock (encProd encUnary encBits (n, pk))` emits a
list of at most `clock` entries on every supported run. -/
theorem list_length_le_of_runOracle {Entry : Type} (encEntry : Entry ↪ List Bool)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    {p : FunctionOracleComp Bool (List Entry)} {n clock : ℕ} {pk : List Bool}
    (hp : ∀ (State : Type) (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle ((encList encEntry) <$> p) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle clock (encProd encUnary encBits (n, pk))) s)
    {State : Type} (oracle : Bool × List Bool → StateT State PMF (List Bool))
    {s s' : State} {entries : List Entry}
    (hmem : (entries, s') ∈ (ProbOracleComp.runWith oracle p s).support) :
    entries.length ≤ clock := by
  have hmap : (encList encEntry entries, s') ∈
      (ProbOracleComp.runWith oracle ((encList encEntry) <$> p) s).support := by
    rw [ProbOracleComp.runWith_map]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(entries, s'), hmem, rfl⟩
  rw [hp State oracle s] at hmap
  exact (length_le_length_encList encEntry entries).trans
    (machine.length_output_runOracle_le oracle clock _ _ s s' hmap)

private theorem exists_computesOracleInTime_of_clockFn {Entry : Type}
    (encEntry : Entry ↪ List Bool) (decEntry : Decoder encEntry) (default : Entry)
    (msg sig key : Entry → List Bool)
    (hmsg : ComputableInPolyTime msg encEntry encBits)
    (hsig : ComputableInPolyTime sig encEntry encBits)
    (hkey : ComputableInPolyTime key encEntry encBits)
    {k : ℕ} {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Bool)
    {clockFn : ℕ → ℕ} (hclock : ComputableInPolyTime clockFn encUnary encUnary) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (c d : ℕ),
      ∀ (n pkLen : ℕ) (adv : List Bool → FunctionOracleComp Bool (List Entry)),
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
          ProbOracleComp.runWith oracle ((encList encEntry) <$> adv pk) s =
            ProbOracleComp.runWith oracle
              (machine.runOracle (clockFn n) (encProd encUnary encBits (n, pk))) s) →
        ∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
          ProbOracleComp.runWith oracle
            ((encProd encBits encBits) <$> (do
              let entries ← adv pk
              let _ ← entries.mapM fun e => List.take 0 <$> ProbOracleComp.query (true, key e)
              let idxOpt ← ProbOracleComp.sample
                (Cslib.ProbComp.sampleUniformInterval entries.length 1)
              let chosen := entries.getD (idxOpt.getD 0) default
              return (msg chosen, sig chosen))) s =
            ProbOracleComp.runWith oracle
              (machine'.runOracle (c * (n + pkLen + 1) ^ d)
                (encProd encUnary encBits (n, pk))) s := by
  let clk : List Bool → ℕ := fun w => clockFn ((Decoder.unary.pair Decoder.bits).decode w).1
  have _ := (Decoder.unary.pair Decoder.bits).computableInPolyTime
  have hclk : ComputableInPolyTime clk encBits encUnary := hclock.comp (by realize_ppt)
  have hr1 : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        machine.runOracle (clockFn p.1) (encProd encUnary encBits p)) :=
    ((IsOraclePPTOn.runOracle_of_clock machine hclk).preprocess
      (ComputableInPolyTime.of_eq (encIn := encProd encUnary encBits) (encOut := encBits)
        fun _ => rfl)).congr fun p _ _ _ => by
          dsimp only [clk]
          rw [show delimit (encUnary p.1) ++ encBits p.2 = encProd encUnary encBits p from rfl,
            (Decoder.unary.pair Decoder.bits).decode_enc]
  have hqp : IsOraclePPTOn encBits (encProd encBits encBits)
      (fun raw => queryAndPickEntry default msg sig key ((Decoder.list decEntry).decode raw)) :=
    (isOraclePPTOn_queryAndPickEntry encEntry default msg sig key hmsg hsig hkey).preprocess
      (Decoder.list decEntry).computableInPolyTime
  have hbind : IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p : ℕ × List Bool =>
        machine.runOracle (clockFn p.1) (encProd encUnary encBits p) >>= fun raw =>
          queryAndPickEntry default msg sig key ((Decoder.list decEntry).decode raw)) :=
    hr1.bind hqp
  obtain ⟨t, ht, _, k', Control', hfin, m', hm'⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hbind
  obtain ⟨c0, d, htle⟩ := ht.exists_le
  refine ⟨k', Control', hfin, m', c0 * 2 ^ d, d, fun n pkLen adv hadv pk hpk State oracle s => ?_⟩
  obtain ⟨hlaw_m, hhalt_m⟩ := hm' (n, pk) State oracle s
  refine Eq.trans ?_ (hlaw_m.trans ?_)
  · have hmap :
        (ProbOracleComp.runWith oracle (adv pk) s).map (Prod.map (encList encEntry) id) =
        ProbOracleComp.runWith oracle
          (machine.runOracle (clockFn n) (encProd encUnary encBits (n, pk))) s := by
      simpa [ProbOracleComp.runWith_map] using hadv pk hpk State oracle s
    rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_bind, ← hmap, PMF.bind_map]
    refine congrArg (PMF.map (Prod.map (encProd encBits encBits) id))
      (PMF.bind_congr_on_support _ _ _ fun _ _ => ?_)
    simp [queryAndPickEntry, (Decoder.list decEntry).decode_enc]
  · have hlen_in : (encProd encUnary encBits (n, pk)).length + 1 ≤ 2 * (n + pkLen + 1) := by
      enc_len
    have hle_step : t (n, pk) ≤ c0 * 2 ^ d * (n + pkLen + 1) ^ d :=
      (htle (n, pk)).trans ((Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left hlen_in d)).trans_eq
        (by rw [Nat.mul_pow, ← Nat.mul_assoc]))
    rw [MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_map,
      run_interpret_runOracleConfigFrom_eq_of_halted m' oracle _ hle_step s hhalt_m]

end SharedHelpers

/-! ### 1. Pointwise concrete reductions and `Game.SuccWithin` transfers -/

namespace DecodablePrimeOrderGroupFamily

private theorem succProbability_batchSchnorr_le_of_weights {α : Type}
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ) (bound : ℕ)
    (forger : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry))
    (hbound : ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
      ∀ entries st, (entries, st) ∈ (ProbOracleComp.runWith
        (wordLoggedHandler (encBitString m) (F.schnorrNativeROMScheme n d m) keys.2)
        (forger keys.1) ([], [])).support → entries.length ≤ bound)
    (sample : List WordSchnorrBatchEntry → ProbComp α) (toWeights : α → List ℕ)
    (game : Game)
    (hgame : game =
      (ProbComp.eval (F.schnorrSigKeyGen n d)).bind fun keys =>
        (ProbOracleComp.runWith
          (forgerWorldImpl (F.schnorrNativeROMScheme n d m) keys.2)
          (runLoggedForger (routeWordProgram (encBitString m) (forger keys.1))) []).bind
          fun ((entries, pairs), cache) =>
          (ProbOracleComp.runWith
            (fun (q : Unit × List Bool) st =>
              ((oracle (BitString m) q.2).run st).map (Prod.map List.ofFn id))
            (do
              let cs ← entries.mapM fun e => List.take m <$> ProbOracleComp.query ((), e.hashKey)
              let ws ← ProbOracleComp.sample (sample entries)
              return F.batchSchnorrCheck d entries cs (toWeights ws)) cache).bind
            fun (verified, _) =>
            PMF.pure (verified && entries.all (fun e => e.pk == keys.1) &&
              entries.any (fun e => !(pairs.map Prod.fst).contains e.msg)))
    (ε : ℝ≥0)
    (hbad : ∀ (entries : List WordSchnorrBatchEntry) (cs : List (List Bool)),
      entries.length ≤ bound → ∀ hcs : cs.length = entries.length,
      (∃ i : Fin entries.length,
        F.isElem (d, entries[i].pk) = false ∨
        F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1) = false ∨
        F.schnorrSigVerifyBits (d, entries[i].pk, entries[i].msg,
          (Decoder.bits.pair Decoder.bits).decode entries[i].sig, cs[i.cast hcs.symm]) = false) →
      ((ProbComp.eval (sample entries)).map
        fun w => F.batchSchnorrCheck d entries cs (toWeights w)) true ≤ (ε : ℝ≥0∞)) :
    Game.succProbability game ≤
      ((2 * bound : ℕ) : ℝ≥0) * Game.succProbability
        (wordEufCmaGame (encBitString m) (F.schnorrNativeROMScheme n d m)
          (batchToSingleSchnorrForger (fun _ => forger) n)) + ε := by
  rw [Game.succProbability_le_iff_apply_true_le]
  have hflat := batchGame_eq_core (encBitString m) (F.schnorrNativeROMScheme n d m) m
    (fun _ => by simp) WordSchnorrBatchEntry.hashKey (fun _ => sample)
    (fun _ entries cs w => F.batchSchnorrCheck d entries cs (toWeights w))
    (fun pk entries pairs verified => verified && entries.all (fun e => e.pk == pk) &&
      entries.any (fun e => !(pairs.map Prod.fst).contains e.msg)) forger
  rw [hgame.trans hflat]
  have hcore := batchCore_le_wordEufCma (encBitString m) (F.schnorrNativeROMScheme n d m)
    ⟨[], [], []⟩ WordSchnorrBatchEntry.msg WordSchnorrBatchEntry.sig WordSchnorrBatchEntry.hashKey
    forger (fun pk entries => entries.all (fun e => e.pk == pk))
    (fun _ e c => F.isElem (d, e.pk) = true ∧
      F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode e.sig).1) = true ∧
      F.schnorrSigVerifyBits (d, e.pk, e.msg,
        (Decoder.bits.pair Decoder.bits).decode e.sig, List.ofFn c) = true)
    (fun _ entries ds => (ProbComp.eval (sample entries)).map fun w =>
      F.batchSchnorrCheck d entries (ds.map (encBitString m)) (toWeights w))
    (bound := bound) (ε := (ε : ℝ≥0∞)) hbound
    (fun keys _ entries cache' i _ hpkAll hval hlook => by
      have hpk0 : entries[i].pk = keys.1 := by
        simpa using List.all_eq_true.mp hpkAll entries[i] (List.getElem_mem i.isLt)
      simp only [PrimeOrderGroupFamily.schnorrNativeROMScheme,
        PrimeOrderGroupFamily.schnorrEncodedROMScheme, OracleComp.interpret_map,
        OracleComp.interpret_query, StateT.run_map]
      change (_ <$> (oracle (BitString m) entries[i].hashKey).run cache') = _
      rw [run_oracle_of_lookup_eq_some hlook]
      simp only [PMF.monad_map_eq_map, PMF.pure_map, ← hpk0, hval.2.2])
    (fun _ _ entries ds hlen hdsLen ⟨i, hi⟩ =>
      hbad entries (ds.map (encBitString m)) hlen (by simpa using hdsLen)
        ⟨i, by simpa only [not_and_or, Bool.not_eq_true, Fin.getElem_fin, List.getElem_map,
          Fin.val_cast, encBitString_apply] using hi⟩)
  refine hcore.trans_eq ?_
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
    Game.coe_succProbability_ennreal]
  rfl

/-- **Concrete small-exponent Schnorr batch-to-single EUF-CMA reduction**: for any batch forger
`forger` producing at most `bound` entries on supported keys, winning `batchSchnorrSmallGame`
reduces to winning `wordEufCmaGame` via `batchToSingleSchnorrForger` with loss `2 * bound` and
additive soundness error `(F.order d)⁻¹ + (2 ^ ℓ)⁻¹`. -/
theorem succProbability_batchSchnorrSmallGame_le (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m ℓ bound : ℕ)
    (forger : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry))
    (hbound : ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
      ∀ entries st, (entries, st) ∈ (ProbOracleComp.runWith
        (wordLoggedHandler (encBitString m) (F.schnorrNativeROMScheme n d m) keys.2)
        (forger keys.1) ([], [])).support → entries.length ≤ bound) :
    Game.succProbability (F.batchSchnorrSmallGame n d m ℓ forger) ≤
      ((2 * bound : ℕ) : ℝ≥0) * Game.succProbability
        (wordEufCmaGame (encBitString m) (F.schnorrNativeROMScheme n d m)
          (batchToSingleSchnorrForger (fun _ => forger) n)) +
        ((F.order d : ℝ≥0)⁻¹ + (2 ^ ℓ : ℝ≥0)⁻¹) := by
  refine F.succProbability_batchSchnorr_le_of_weights n d m bound forger hbound
    (fun entries => OracleComp.replicate entries.length (BitString.sampleList ℓ))
    (List.map ofBits) (F.batchSchnorrSmallGame n d m ℓ forger)
    (by
      simp only [DecodablePrimeOrderGroupFamily.batchSchnorrSmallGame,
        DecodablePrimeOrderGroupFamily.batchVerifySchnorrWordSmall, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure])
    ((F.order d : ℝ≥0)⁻¹ + (2 ^ ℓ : ℝ≥0)⁻¹)
    fun entries cs _ hcs hbad => by
      simpa [ENNReal.coe_add, ENNReal.coe_inv, Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero,
        pow_ne_zero] using F.eval_batchSchnorrCheck_small_le_inv_q_add_inv d ℓ entries cs hcs hbad

/-- **Concrete full-scalar Schnorr batch-to-single EUF-CMA reduction**: for any batch forger
`forger` producing at most `bound` entries on supported keys, winning `batchSchnorrGame` reduces to
winning `wordEufCmaGame` via `batchToSingleSchnorrForger` with loss `2 * bound` and additive
soundness error `(F.order d)⁻¹ + bound / 2 ^ n`. -/
theorem succProbability_batchSchnorrGame_le (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m bound : ℕ)
    (forger : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry))
    (hbound : ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
      ∀ entries st, (entries, st) ∈ (ProbOracleComp.runWith
        (wordLoggedHandler (encBitString m) (F.schnorrNativeROMScheme n d m) keys.2)
        (forger keys.1) ([], [])).support → entries.length ≤ bound) :
    Game.succProbability (F.batchSchnorrGame n d m forger) ≤
      ((2 * bound : ℕ) : ℝ≥0) * Game.succProbability
        (wordEufCmaGame (encBitString m) (F.schnorrNativeROMScheme n d m)
          (batchToSingleSchnorrForger (fun _ => forger) n)) +
        ((F.order d : ℝ≥0)⁻¹ + (bound : ℝ≥0) / (2 ^ n : ℝ≥0)) := by
  refine F.succProbability_batchSchnorr_le_of_weights n d m bound forger hbound
    (fun entries => OracleComp.replicate entries.length (F.sampleExp n d)) id
    (F.batchSchnorrGame n d m forger)
    (by
      simp only [DecodablePrimeOrderGroupFamily.batchSchnorrGame,
        DecodablePrimeOrderGroupFamily.batchVerifySchnorrWord, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, id])
    ((F.order d : ℝ≥0)⁻¹ + (bound : ℝ≥0) / (2 ^ n : ℝ≥0))
    fun entries cs hlen hcs hbad => by
      have hev := F.eval_batchSchnorrCheck_sampleExp_le_inv_q n d entries cs hcs hbad
      have hlen' : (((entries.length : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) ≤
          (((bound : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
        exact_mod_cast div_le_div_of_nonneg_right (Nat.cast_le.mpr hlen) (by positivity)
      refine hev.trans ((add_le_add le_rfl hlen').trans_eq ?_)
      simp [ENNReal.coe_add, ENNReal.coe_inv, Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero]

private theorem succWithin_batch_of_single {BatchEntry : Type} {BatchRes SingleRes : Type*}
    {WithinBatch : ℕ → BatchRes →
      (ℕ → List Bool → FunctionOracleComp Bool (List BatchEntry)) → Prop}
    {WithinSingle : ℕ → SingleRes →
      (ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) → Prop}
    (singleGame : ℕ → (List Bool → FunctionOracleComp Bool (List Bool × List Bool)) → Game)
    (batchGame : ℕ → (List Bool → FunctionOracleComp Bool (List BatchEntry)) → Game)
    (reduce : (ℕ → List Bool → FunctionOracleComp Bool (List BatchEntry)) →
      ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hred : ∀ A n, reduce (fun _ => A n) n = reduce A n)
    (mapRes : ℕ → BatchRes → SingleRes) (bound : ℕ → BatchRes → ℕ)
    (err : ℕ → BatchRes → ℝ≥0) {εSingle : ℕ → SingleRes → ℝ≥0}
    (hSingle : Game.SuccWithin (fun A n => singleGame n (A n)) WithinSingle εSingle)
    (hmap : ∀ n r A, WithinBatch n r A → WithinSingle n (mapRes n r) (reduce A))
    (hle : ∀ n r A, WithinBatch n r A →
      Game.succProbability (batchGame n (A n)) ≤
        ((2 * bound n r : ℕ) : ℝ≥0) *
          Game.succProbability (singleGame n (reduce (fun _ => A n) n)) + err n r) :
    Game.SuccWithin (fun A n => batchGame n (A n)) WithinBatch
      (fun n r => ((2 * bound n r : ℕ) : ℝ≥0) * εSingle n (mapRes n r) + err n r) := by
  refine Game.SuccWithin.of_reduction (target := fun A n => batchGame n (A n))
    hSingle reduce mapRes (fun n r => ((2 * bound n r : ℕ) : ℝ≥0)) err hmap
    fun n r A hw => ?_
  simpa [hred A n] using hle n r A hw

/-- Lift any concrete `Game.SuccWithin` bound for `wordEufCmaGame` of `schnorrNativeROMScheme`
to concrete `Game.SuccWithin` security of `batchSchnorrSmallGame`. -/
theorem batchSchnorrSmall_succWithin_of_wordEufCma {BatchRes SingleRes : Type*}
    (F : DecodablePrimeOrderGroupFamily) (description : ℕ → F.Desc) (width weightBits : ℕ → ℕ)
    {WithinBatch : ℕ → BatchRes →
      (ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) → Prop}
    {WithinSingle : ℕ → SingleRes →
      (ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) → Prop}
    (mapRes : ℕ → BatchRes → SingleRes) (bound : ℕ → BatchRes → ℕ)
    {εSingle : ℕ → SingleRes → ℝ≥0}
    (hSingle : Game.SuccWithin
      (fun A n => wordEufCmaGame (encBitString (width n))
        (F.schnorrNativeROMScheme n (description n) (width n)) (A n))
      WithinSingle εSingle)
    (hmap : ∀ n r A, WithinBatch n r A →
      WithinSingle n (mapRes n r) (batchToSingleSchnorrForger A))
    (hbound : ∀ n r A, WithinBatch n r A →
      ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n (description n))).support,
      ∀ entries st, (entries, st) ∈ (ProbOracleComp.runWith
        (wordLoggedHandler (encBitString (width n))
          (F.schnorrNativeROMScheme n (description n) (width n)) keys.2)
        (A n keys.1) ([], [])).support → entries.length ≤ bound n r) :
    Game.SuccWithin
      (fun A n => F.batchSchnorrSmallGame n (description n) (width n) (weightBits n) (A n))
      WithinBatch
      (fun n r => ((2 * bound n r : ℕ) : ℝ≥0) * εSingle n (mapRes n r) +
        ((F.order (description n) : ℝ≥0)⁻¹ + (2 ^ weightBits n : ℝ≥0)⁻¹)) := by
  refine succWithin_batch_of_single
    (fun n A => wordEufCmaGame (encBitString (width n))
      (F.schnorrNativeROMScheme n (description n) (width n)) A)
    (fun n A => F.batchSchnorrSmallGame n (description n) (width n) (weightBits n) A)
    batchToSingleSchnorrForger (fun _ _ => rfl) mapRes bound
    (fun n _ => (F.order (description n) : ℝ≥0)⁻¹ + (2 ^ weightBits n : ℝ≥0)⁻¹)
    hSingle hmap fun n r A hw =>
      F.succProbability_batchSchnorrSmallGame_le n (description n) (width n) (weightBits n)
        (bound n r) (A n) (hbound n r A hw)

/-- Lift any concrete `Game.SuccWithin` bound for `wordEufCmaGame` of `schnorrNativeROMScheme`
to concrete `Game.SuccWithin` security of `batchSchnorrGame`. -/
theorem batchSchnorr_succWithin_of_wordEufCma {BatchRes SingleRes : Type*}
    (F : DecodablePrimeOrderGroupFamily) (description : ℕ → F.Desc) (width : ℕ → ℕ)
    {WithinBatch : ℕ → BatchRes →
      (ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) → Prop}
    {WithinSingle : ℕ → SingleRes →
      (ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) → Prop}
    (mapRes : ℕ → BatchRes → SingleRes) (bound : ℕ → BatchRes → ℕ)
    {εSingle : ℕ → SingleRes → ℝ≥0}
    (hSingle : Game.SuccWithin
      (fun A n => wordEufCmaGame (encBitString (width n))
        (F.schnorrNativeROMScheme n (description n) (width n)) (A n))
      WithinSingle εSingle)
    (hmap : ∀ n r A, WithinBatch n r A →
      WithinSingle n (mapRes n r) (batchToSingleSchnorrForger A))
    (hbound : ∀ n r A, WithinBatch n r A →
      ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n (description n))).support,
      ∀ entries st, (entries, st) ∈ (ProbOracleComp.runWith
        (wordLoggedHandler (encBitString (width n))
          (F.schnorrNativeROMScheme n (description n) (width n)) keys.2)
        (A n keys.1) ([], [])).support → entries.length ≤ bound n r) :
    Game.SuccWithin
      (fun A n => F.batchSchnorrGame n (description n) (width n) (A n))
      WithinBatch
      (fun n r => ((2 * bound n r : ℕ) : ℝ≥0) * εSingle n (mapRes n r) +
        ((F.order (description n) : ℝ≥0)⁻¹ + (bound n r : ℝ≥0) / (2 ^ n : ℝ≥0))) := by
  refine succWithin_batch_of_single
    (fun n A => wordEufCmaGame (encBitString (width n))
      (F.schnorrNativeROMScheme n (description n) (width n)) A)
    (fun n A => F.batchSchnorrGame n (description n) (width n) A)
    batchToSingleSchnorrForger (fun _ _ => rfl) mapRes bound
    (fun n r => (F.order (description n) : ℝ≥0)⁻¹ + (bound n r : ℝ≥0) / (2 ^ n : ℝ≥0))
    hSingle hmap fun n r A hw =>
      F.succProbability_batchSchnorrGame_le n (description n) (width n) (bound n r) (A n)
        (hbound n r A hw)

end DecodablePrimeOrderGroupFamily

namespace DecodablePairingGroupFamily

/-- **Concrete shared-public-key BLS batch-to-single EUF-CMA reduction**: for any batch forger
`forger` producing at most `bound` entries on supported keys, winning `batchBLSGame` reduces to
winning `wordEufCmaGame` via `batchToSingleBLSForger` with loss `2 * bound` and additive soundness
error `(P.G₀.order d)⁻¹ + bound / 2 ^ n`. -/
theorem succProbability_batchBLSGame_le (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (limit bound : ℕ)
    (hlim : ∀ h : P.G₀.Carrier d, (P.G₀.encode d h).length ≤ limit)
    (forger : List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry))
    (hbound : ∀ keys ∈ (ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)).support,
      ∀ entries st, (entries, st) ∈ (ProbOracleComp.runWith
        (wordLoggedHandler ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
          (P.blsNativeROMScheme n d) keys.2)
        (forger keys.1) ([], [])).support → entries.length ≤ bound) :
    Game.succProbability (P.batchBLSGame n d limit forger) ≤
      ((2 * bound : ℕ) : ℝ≥0) * Game.succProbability
        (wordEufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (P.blsNativeROMScheme n d)
          (batchToSingleBLSForger (fun _ => forger) n)) +
        ((P.G₀.order d : ℝ≥0)⁻¹ + (bound : ℝ≥0) / (2 ^ n : ℝ≥0)) := by
  rw [Game.succProbability_le_iff_apply_true_le]
  have hflat := batchGame_eq_core ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    (P.blsNativeROMScheme n d) limit hlim WordBLSBatchEntry.msg
    (fun _ es => OracleComp.replicate es.length (P.G₀.sampleExp n d))
    (P.batchBLSCheckShared d) (fun _ es pairs v =>
      v && es.any (fun e => !(pairs.map Prod.fst).contains e.msg)) forger
  rw [show (P.batchBLSGame n d limit forger : PMF Bool) = _ from by
    simp only [DecodablePairingGroupFamily.batchBLSGame,
      DecodablePairingGroupFamily.batchVerifyBLSWordShared, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure]
    exact hflat]
  have hcore := batchCore_le_wordEufCma ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    (P.blsNativeROMScheme n d) ⟨[], []⟩
    WordBLSBatchEntry.msg WordBLSBatchEntry.sig WordBLSBatchEntry.msg forger (fun _ _ => true)
    (fun pk e h => P.isElem₀ (d, e.sig) = true ∧
      P.pairEncoded (d, P.G₀.encode d h, pk) =
        P.pairEncoded (d, e.sig, P.G₁.encode d (P.G₁.generator d)))
    (fun pk es ds => (ProbComp.eval (OracleComp.replicate es.length (P.G₀.sampleExp n d))).map
      fun ws => P.batchBLSCheckShared d pk es
        (ds.map (⟨P.G₀.encode d, P.G₀.encode_injective d⟩ : P.G₀.Carrier d ↪ List Bool)) ws)
    (bound := bound)
    (ε := (P.G₀.order d : ℝ≥0∞)⁻¹ + (((bound : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞))
    hbound
    (fun keys _ entries cache' i _ _ hval hlook => by
      simp only [DecodablePairingGroupFamily.blsNativeROMScheme, OracleComp.interpret_map,
        OracleComp.interpret_query, StateT.run_map]
      change (_ <$> (oracle (P.G₀.Carrier d) entries[i].msg).run cache') = _
      rw [run_oracle_of_lookup_eq_some hlook]
      simp only [PMF.monad_map_eq_map, PMF.pure_map, hval.1, hval.2, decide_true, Bool.and_self])
    (fun keys hkeys entries ds hlen hdsLen hinv => by
      obtain ⟨u, hu⟩ := bls_keyGen_mem_support P n d hkeys
      let hFn : Fin entries.length → P.G₀.Carrier d := fun i => ds[i.cast hdsLen.symm]
      rw [← hu, show ds.map (⟨P.G₀.encode d, P.G₀.encode_injective d⟩ :
          P.G₀.Carrier d ↪ List Bool) = List.ofFn fun i => P.G₀.encode d (hFn i) from
        List.ext_getElem (by simp [hdsLen]) fun _ _ _ => by simp [hFn]]
      exact (P.eval_batchBLSCheckShared_le_inv_q n d u entries hFn (by
        simpa only [not_and_or, Bool.not_eq_true, ← hu, hFn] using hinv)).trans
        (add_le_add le_rfl (by
          exact_mod_cast div_le_div_of_nonneg_right (Nat.cast_le.mpr hlen) (by positivity))))
  simp only [Bool.and_true] at hcore
  refine hcore.trans_eq ?_
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero),
    Game.coe_succProbability_ennreal]
  rfl

/-- Lift any concrete `Game.SuccWithin` bound for `wordEufCmaGame` of `blsNativeROMScheme` to
concrete `Game.SuccWithin` security of `batchBLSGame`. -/
theorem batchBLS_succWithin_of_wordEufCma {BatchRes SingleRes : Type*}
    (P : DecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    [∀ n, Fintype (P.G₀.Carrier (description n))] (limit : ℕ → ℕ)
    (hlim : ∀ n (h : P.G₀.Carrier (description n)),
      (P.G₀.encode (description n) h).length ≤ limit n)
    {WithinBatch : ℕ → BatchRes →
      (ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry)) → Prop}
    {WithinSingle : ℕ → SingleRes →
      (ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) → Prop}
    (mapRes : ℕ → BatchRes → SingleRes) (bound : ℕ → BatchRes → ℕ)
    {εSingle : ℕ → SingleRes → ℝ≥0}
    (hSingle : Game.SuccWithin
      (fun A n => wordEufCmaGame
        ⟨P.G₀.encode (description n), P.G₀.encode_injective (description n)⟩
        (P.blsNativeROMScheme n (description n)) (A n))
      WithinSingle εSingle)
    (hmap : ∀ n r A, WithinBatch n r A →
      WithinSingle n (mapRes n r) (batchToSingleBLSForger A))
    (hbound : ∀ n r A, WithinBatch n r A →
      ∀ keys ∈ (ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n (description n))).support,
      ∀ entries st, (entries, st) ∈ (ProbOracleComp.runWith
        (wordLoggedHandler ⟨P.G₀.encode (description n), P.G₀.encode_injective (description n)⟩
          (P.blsNativeROMScheme n (description n)) keys.2)
        (A n keys.1) ([], [])).support → entries.length ≤ bound n r) :
    Game.SuccWithin
      (fun A n => P.batchBLSGame n (description n) (limit n) (A n))
      WithinBatch
      (fun n r => ((2 * bound n r : ℕ) : ℝ≥0) * εSingle n (mapRes n r) +
        ((P.G₀.order (description n) : ℝ≥0)⁻¹ + (bound n r : ℝ≥0) / (2 ^ n : ℝ≥0))) := by
  refine DecodablePrimeOrderGroupFamily.succWithin_batch_of_single
    (fun n A => wordEufCmaGame
      ⟨P.G₀.encode (description n), P.G₀.encode_injective (description n)⟩
      (P.blsNativeROMScheme n (description n)) A)
    (fun n A => P.batchBLSGame n (description n) (limit n) A)
    batchToSingleBLSForger (fun _ _ => rfl) mapRes bound
    (fun n r => (P.G₀.order (description n) : ℝ≥0)⁻¹ + (bound n r : ℝ≥0) / (2 ^ n : ℝ≥0))
    hSingle hmap fun n r A hw =>
      P.succProbability_batchBLSGame_le n (description n) (limit n) (bound n r) (hlim n) (A n)
        (hbound n r A hw)

end DecodablePairingGroupFamily

/-! ### 2. End-to-end concrete `(t, q, ε)` Schnorr batch → DiscreteLog reductions -/

namespace DecodablePrimeOrderGroupFamily

private theorem exists_batchToSingleSchnorr_discreteLog_of_clockFn
    (F : DecodablePrimeOrderGroupFamily) {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) {clockFn : ℕ → ℕ}
    (hclockFn : ComputableInPolyTime clockFn encUnary encUnary)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (C_d D_d c₁ d₁ : ℕ),
      ∀ (n q bound pkLen : ℕ) (d : F.Desc), 2 ^ width n ≤ F.order d →
        (∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen) →
        ∀ (adv : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)),
        (∀ pk : List Bool, pk.length ≤ pkLen → (adv pk).IsQueryBounded q) →
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
          ProbOracleComp.runWith oracle ((encList encWordSchnorrBatchEntry) <$> adv pk) s =
            ProbOracleComp.runWith oracle
              (machine.runOracle (clockFn n) (encProd encUnary encBits (n, pk))) s) →
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
          (entries : List WordSchnorrBatchEntry),
          (entries, s') ∈ (ProbOracleComp.runWith oracle (adv pk) s).support →
            entries.length ≤ bound) →
        let clock' := c₁ * (n + pkLen + 1) ^ d₁
        let dlAdv := F.schnorrConcreteForkingAdversary machine' width clock' (q + bound) pkLen
        ComputesInTimeOn F.encDiscreteLogInput encBits
          (fun (n', d', pk') => C_d * (n' + (F.encDesc d').length + pk'.length +
            clock' + (q + bound) + pkLen + 1) ^ D_d)
          (fun (n', d', pk') => dlAdv n' (d', pk')) ∧
        IsPPTOn F.encDiscreteLogInput encBits (fun input => dlAdv input.1 input.2) ∧
        Game.succProbability (wordEufCmaGame (encBitString (width n))
            (F.schnorrNativeROMScheme n d (width n))
            (batchToSingleSchnorrForger (fun _ => adv) n)) ≤
          PrimeOrderGroupFamily.schnorrConcreteError (q + bound) n (width n) (Game.succProbability
            (F.discreteLogGame (fun _ => PMF.pure d) dlAdv n)) := by
  obtain ⟨k', Control', hfin', m', c₁, d₁, hm'⟩ := exists_computesOracleInTime_of_clockFn
    encWordSchnorrBatchEntry decWordSchnorrBatchEntry ⟨[], [], []⟩
    WordSchnorrBatchEntry.msg WordSchnorrBatchEntry.sig WordSchnorrBatchEntry.hashKey
    (by realize_ppt) (by realize_ppt) (by realize_ppt [WordSchnorrBatchEntry.hashKey])
    machine hclockFn
  obtain ⟨C_d, D_d, htime⟩ :=
    F.toPrimeOrderGroupFamily.exists_computesInTimeOn_schnorrConcreteForkingAdversary m' hwidth
  refine ⟨k', Control', hfin', m', C_d, D_d, c₁, d₁,
    fun n q bound pkLen d hm hpk adv hq hadv hbound => ?_⟩
  let clock' := c₁ * (n + pkLen + 1) ^ d₁
  refine ⟨htime clock' (q + bound) pkLen,
    F.toPrimeOrderGroupFamily.isPPTOn_schnorrConcreteForkingAdversary m' hwidth clock' (q + bound)
      pkLen,
    F.toPrimeOrderGroupFamily.succProbability_wordEufCmaGame_schnorrNativeROMScheme_le
      m' width n clock' (q + bound) pkLen d hm hpk
      (batchToSingleSchnorrForger (fun _ => adv) n)
      (fun pk hpk_len => isQueryBounded_batchToSingleSchnorrForger (fun _ => adv)
        (hq pk hpk_len) (fun State oracle s s' entries hmem =>
          hbound pk hpk_len State oracle s s' entries hmem))
      (fun pk hpk_len State oracle s => by
        simpa [batchToSingleSchnorrForger] using
          hm' n pkLen adv hadv pk hpk_len State oracle s)⟩

private theorem schnorrKeyGen_length_le_and_logged_bound
    (F : DecodablePrimeOrderGroupFamily) {n m bound pkLen : ℕ} {d : F.Desc}
    (hpk : ∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen)
    {adv : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)}
    (hbound : ∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (entries : List WordSchnorrBatchEntry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle (adv pk) s).support →
        entries.length ≤ bound)
    {keys : List Bool × List Bool} (hk : keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support)
    {entries : List WordSchnorrBatchEntry}
    {st : List (List Bool × List Bool) × List (List Bool × BitString m)}
    (hmem : (entries, st) ∈ (ProbOracleComp.runWith
      (wordLoggedHandler (encBitString m) (F.schnorrNativeROMScheme n d m) keys.2)
      (adv keys.1) ([], [])).support) :
    entries.length ≤ bound := by
  rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hk
  obtain ⟨α, _, rfl⟩ := hk
  exact hbound _ (hpk (α • F.generator d)) _ _ _ _ _ hmem

/-- **End-to-end non-uniform concrete Schnorr small-exponent batch → DiscreteLog reduction**:
given any oracle `MultiTapePTM` `machine` with computable clock bound `clockFn`, produces one
fixed `MultiTapePTM` `machine'` and parameter-independent constants `(C_d, D_d, c₁, d₁)` such that
for every `(n, q, bound, pkLen, ℓ, d)` and batch forger `adv` realized by `machine` in `clockFn n`
steps with `q` queries and batch length `bound`, `dlAdv` reduces `batchSchnorrSmallGame` to
`F.discreteLogGame` in `clock' := c₁ * (n + pkLen + 1) ^ d₁` steps with advantage bound
`(2 * bound) * schnorrConcreteError (q + bound) n (width n) ε_DL + ((F.order d)⁻¹ + (2 ^ ℓ)⁻¹)`. -/
theorem exists_batchSchnorrSmall_concreteDiscreteLogReduction
    (F : DecodablePrimeOrderGroupFamily) {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) {clockFn : ℕ → ℕ}
    (hclockFn : ComputableInPolyTime clockFn encUnary encUnary)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (C_d D_d c₁ d₁ : ℕ),
      ∀ (n q bound pkLen ℓ : ℕ) (d : F.Desc), 2 ^ width n ≤ F.order d →
        (∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen) →
        ∀ (adv : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)),
        (∀ pk : List Bool, pk.length ≤ pkLen → (adv pk).IsQueryBounded q) →
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
          ProbOracleComp.runWith oracle ((encList encWordSchnorrBatchEntry) <$> adv pk) s =
            ProbOracleComp.runWith oracle
              (machine.runOracle (clockFn n) (encProd encUnary encBits (n, pk))) s) →
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
          (entries : List WordSchnorrBatchEntry),
          (entries, s') ∈ (ProbOracleComp.runWith oracle (adv pk) s).support →
            entries.length ≤ bound) →
        let clock' := c₁ * (n + pkLen + 1) ^ d₁
        let dlAdv := F.schnorrConcreteForkingAdversary machine' width clock' (q + bound) pkLen
        ComputesInTimeOn F.encDiscreteLogInput encBits
          (fun (n', d', pk') => C_d * (n' + (F.encDesc d').length + pk'.length +
            clock' + (q + bound) + pkLen + 1) ^ D_d)
          (fun (n', d', pk') => dlAdv n' (d', pk')) ∧
        IsPPTOn F.encDiscreteLogInput encBits (fun input => dlAdv input.1 input.2) ∧
        Game.succProbability (F.batchSchnorrSmallGame n d (width n) ℓ adv) ≤
          ((2 * bound : ℕ) : ℝ≥0) * PrimeOrderGroupFamily.schnorrConcreteError
              (q + bound) n (width n)
            (Game.succProbability (F.discreteLogGame (fun _ => PMF.pure d) dlAdv n)) +
            ((F.order d : ℝ≥0)⁻¹ + (2 ^ ℓ : ℝ≥0)⁻¹) := by
  obtain ⟨k', Control', hfin', m', C_d, D_d, c₁, d₁, hcore⟩ :=
    F.exists_batchToSingleSchnorr_discreteLog_of_clockFn machine hclockFn hwidth
  refine ⟨k', Control', hfin', m', C_d, D_d, c₁, d₁,
    fun n q bound pkLen ℓ d hm hpk adv hq hadv hbound => ?_⟩
  obtain ⟨htime, hppt, hsingle⟩ := hcore n q bound pkLen d hm hpk adv hq hadv hbound
  have hbatch := F.succProbability_batchSchnorrSmallGame_le n d (width n) ℓ bound adv
    fun keys hk entries st hmem =>
      F.schnorrKeyGen_length_le_and_logged_bound hpk hbound hk hmem
  exact ⟨htime, hppt,
    hbatch.trans (add_le_add (mul_le_mul_of_nonneg_left hsingle (by positivity)) le_rfl)⟩

private theorem exists_batchToSingleSchnorr_uniform_discreteLog
    (F : DecodablePrimeOrderGroupFamily)
    {description : ℕ → F.Desc} {width cap q bound pkLen : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ n (u : F.Carrier (description n)), (F.encode (description n) u).length ≤ pkLen n)
    {t : ℕ → ℕ → ℕ}
    {adv : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)}
    (hcomp : ComputesOracleInTime (encList encWordSchnorrBatchEntry) t adv)
    (hcap_le : ∀ n m, m ≤ pkLen n → t n m ≤ cap n)
    (hq : ∀ n (pk : List Bool), pk.length ≤ pkLen n → (adv n pk).IsQueryBounded (q n))
    (hbound : ∀ n (pk : List Bool), pk.length ≤ pkLen n → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (entries : List WordSchnorrBatchEntry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle (adv n pk) s).support →
        entries.length ≤ bound n) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (C_d D_d c₁ d₁ : ℕ),
      ∀ n : ℕ,
        let clock' := c₁ * (n + pkLen n + 1) ^ d₁
        let dlAdv := F.schnorrConcreteForkingAdversary machine' width clock' (q n + bound n)
          (pkLen n)
        ComputesInTimeOn F.encDiscreteLogInput encBits
          (fun (n', d', pk') =>
            C_d * (n' + (F.encDesc d').length + pk'.length + clock' + (q n + bound n) +
              pkLen n + 1) ^ D_d)
          (fun (n', d', pk') => dlAdv n' (d', pk')) ∧
        IsPPTOn F.encDiscreteLogInput encBits (fun input => dlAdv input.1 input.2) ∧
        Game.succProbability (wordEufCmaGame (encBitString (width n))
            (F.schnorrNativeROMScheme n (description n) (width n))
            (batchToSingleSchnorrForger (fun _ => adv n) n)) ≤
          PrimeOrderGroupFamily.schnorrConcreteError (q n + bound n) n (width n)
            (Game.succProbability
              (F.discreteLogGame (fun _ => PMF.pure (description n)) dlAdv n)) := by
  obtain ⟨_, k, Control, hfin, machine, hmach⟩ := hcomp
  obtain ⟨k', Control', hfin', m', C_d, D_d, c₁, d₁, hcore⟩ :=
    F.exists_batchToSingleSchnorr_discreteLog_of_clockFn machine hcap hwidth
  refine ⟨k', Control', hfin', m', C_d, D_d, c₁, d₁, fun n => ?_⟩
  have hadv_n : ∀ pk : List Bool, pk.length ≤ pkLen n → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle ((encList encWordSchnorrBatchEntry) <$> adv n pk) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle (cap n) (encProd encUnary encBits (n, pk))) s := by
    intro pk hpk_len State oracle s
    obtain ⟨hlaw, hhalt⟩ := hmach (n, pk) State oracle s
    rw [hlaw, MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
      run_interpret_runOracleConfigFrom_eq_of_halted machine oracle _
        (hcap_le n pk.length hpk_len) s hhalt]
  exact hcore n (q n) (bound n) (pkLen n) (description n) (hwq n) (hpk n) (adv n) (hq n) hadv_n
    (hbound n)

/-- **Uniform end-to-end concrete Schnorr small-exponent batch → DiscreteLog reduction**: given a
batch forger `adv` realized by `ComputesOracleInTime` within computable step cap `cap n`, yields
one fixed `MultiTapePTM` `machine'` and parameter-independent constants `(C_d, D_d, c₁, d₁)` valid
for every security parameter `n` and group description `description n`. -/
theorem exists_batchSchnorrSmall_uniformConcreteDiscreteLogReduction
    (F : DecodablePrimeOrderGroupFamily)
    {description : ℕ → F.Desc} {width cap q bound pkLen weightBits : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ n (u : F.Carrier (description n)), (F.encode (description n) u).length ≤ pkLen n)
    {t : ℕ → ℕ → ℕ}
    {adv : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)}
    (hcomp : ComputesOracleInTime (encList encWordSchnorrBatchEntry) t adv)
    (hcap_le : ∀ n m, m ≤ pkLen n → t n m ≤ cap n)
    (hq : ∀ n (pk : List Bool), pk.length ≤ pkLen n → (adv n pk).IsQueryBounded (q n))
    (hbound : ∀ n (pk : List Bool), pk.length ≤ pkLen n → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (entries : List WordSchnorrBatchEntry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle (adv n pk) s).support →
        entries.length ≤ bound n) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (C_d D_d c₁ d₁ : ℕ),
      ∀ n : ℕ,
        let clock' := c₁ * (n + pkLen n + 1) ^ d₁
        let dlAdv := F.schnorrConcreteForkingAdversary machine' width clock' (q n + bound n)
          (pkLen n)
        ComputesInTimeOn F.encDiscreteLogInput encBits
          (fun (n', d', pk') =>
            C_d * (n' + (F.encDesc d').length + pk'.length + clock' + (q n + bound n) +
              pkLen n + 1) ^ D_d)
          (fun (n', d', pk') => dlAdv n' (d', pk')) ∧
        IsPPTOn F.encDiscreteLogInput encBits (fun input => dlAdv input.1 input.2) ∧
        Game.succProbability
            (F.batchSchnorrSmallGame n (description n) (width n) (weightBits n) (adv n)) ≤
          ((2 * bound n : ℕ) : ℝ≥0) * PrimeOrderGroupFamily.schnorrConcreteError
              (q n + bound n) n (width n)
            (Game.succProbability
              (F.discreteLogGame (fun _ => PMF.pure (description n)) dlAdv n)) +
            ((F.order (description n) : ℝ≥0)⁻¹ + (2 ^ weightBits n : ℝ≥0)⁻¹) := by
  obtain ⟨k', Control', hfin', m', C_d, D_d, c₁, d₁, hcore⟩ :=
    F.exists_batchToSingleSchnorr_uniform_discreteLog hwidth hcap hwq hpk hcomp hcap_le hq hbound
  refine ⟨k', Control', hfin', m', C_d, D_d, c₁, d₁, fun n => ?_⟩
  obtain ⟨htime, hppt, hsingle⟩ := hcore n
  have hbatch := F.succProbability_batchSchnorrSmallGame_le n (description n) (width n)
    (weightBits n) (bound n) (adv n) fun keys hk entries st hmem =>
      F.schnorrKeyGen_length_le_and_logged_bound (hpk n) (hbound n) hk hmem
  exact ⟨htime, hppt,
    hbatch.trans (add_le_add (mul_le_mul_of_nonneg_left hsingle (by positivity)) le_rfl)⟩

/-- **End-to-end non-uniform concrete Schnorr full-scalar batch → DiscreteLog reduction**:
given any oracle `MultiTapePTM` `machine` with computable clock bound `clockFn`, produces one
fixed `MultiTapePTM` `machine'` and parameter-independent constants `(C_d, D_d, c₁, d₁)` such that
for every `(n, q, bound, pkLen, d)` and batch forger `adv` realized by `machine` in `clockFn n`
steps with `q` queries and batch length `bound`, `dlAdv` reduces `batchSchnorrGame` to
`F.discreteLogGame` in `clock' := c₁ * (n + pkLen + 1) ^ d₁` steps with advantage bound
`(2 * bound) * schnorrConcreteError (q + bound) n (width n) ε_DL +`
`((F.order d)⁻¹ + bound / 2 ^ n)`. -/
theorem exists_batchSchnorr_concreteDiscreteLogReduction
    (F : DecodablePrimeOrderGroupFamily) {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) {clockFn : ℕ → ℕ}
    (hclockFn : ComputableInPolyTime clockFn encUnary encUnary)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (C_d D_d c₁ d₁ : ℕ),
      ∀ (n q bound pkLen : ℕ) (d : F.Desc), 2 ^ width n ≤ F.order d →
        (∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen) →
        ∀ (adv : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)),
        (∀ pk : List Bool, pk.length ≤ pkLen → (adv pk).IsQueryBounded q) →
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
          ProbOracleComp.runWith oracle ((encList encWordSchnorrBatchEntry) <$> adv pk) s =
            ProbOracleComp.runWith oracle
              (machine.runOracle (clockFn n) (encProd encUnary encBits (n, pk))) s) →
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
          (entries : List WordSchnorrBatchEntry),
          (entries, s') ∈ (ProbOracleComp.runWith oracle (adv pk) s).support →
            entries.length ≤ bound) →
        let clock' := c₁ * (n + pkLen + 1) ^ d₁
        let dlAdv := F.schnorrConcreteForkingAdversary machine' width clock' (q + bound) pkLen
        ComputesInTimeOn F.encDiscreteLogInput encBits
          (fun (n', d', pk') => C_d * (n' + (F.encDesc d').length + pk'.length +
            clock' + (q + bound) + pkLen + 1) ^ D_d)
          (fun (n', d', pk') => dlAdv n' (d', pk')) ∧
        IsPPTOn F.encDiscreteLogInput encBits (fun input => dlAdv input.1 input.2) ∧
        Game.succProbability (F.batchSchnorrGame n d (width n) adv) ≤
          ((2 * bound : ℕ) : ℝ≥0) * PrimeOrderGroupFamily.schnorrConcreteError
              (q + bound) n (width n)
            (Game.succProbability (F.discreteLogGame (fun _ => PMF.pure d) dlAdv n)) +
            ((F.order d : ℝ≥0)⁻¹ + (bound : ℝ≥0) / (2 ^ n : ℝ≥0)) := by
  obtain ⟨k', Control', hfin', m', C_d, D_d, c₁, d₁, hcore⟩ :=
    F.exists_batchToSingleSchnorr_discreteLog_of_clockFn machine hclockFn hwidth
  refine ⟨k', Control', hfin', m', C_d, D_d, c₁, d₁,
    fun n q bound pkLen d hm hpk adv hq hadv hbound => ?_⟩
  obtain ⟨htime, hppt, hsingle⟩ := hcore n q bound pkLen d hm hpk adv hq hadv hbound
  have hbatch := F.succProbability_batchSchnorrGame_le n d (width n) bound adv
    fun keys hk entries st hmem =>
      F.schnorrKeyGen_length_le_and_logged_bound hpk hbound hk hmem
  exact ⟨htime, hppt,
    hbatch.trans (add_le_add (mul_le_mul_of_nonneg_left hsingle (by positivity)) le_rfl)⟩

/-- **Uniform end-to-end concrete Schnorr full-scalar batch → DiscreteLog reduction**: given a
batch forger `adv` realized by `ComputesOracleInTime` within computable step cap `cap n`, yields
one fixed `MultiTapePTM` `machine'` and parameter-independent constants `(C_d, D_d, c₁, d₁)` valid
for every security parameter `n` and group description `description n`. -/
theorem exists_batchSchnorr_uniformConcreteDiscreteLogReduction
    (F : DecodablePrimeOrderGroupFamily)
    {description : ℕ → F.Desc} {width cap q bound pkLen : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ n (u : F.Carrier (description n)), (F.encode (description n) u).length ≤ pkLen n)
    {t : ℕ → ℕ → ℕ}
    {adv : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)}
    (hcomp : ComputesOracleInTime (encList encWordSchnorrBatchEntry) t adv)
    (hcap_le : ∀ n m, m ≤ pkLen n → t n m ≤ cap n)
    (hq : ∀ n (pk : List Bool), pk.length ≤ pkLen n → (adv n pk).IsQueryBounded (q n))
    (hbound : ∀ n (pk : List Bool), pk.length ≤ pkLen n → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (entries : List WordSchnorrBatchEntry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle (adv n pk) s).support →
        entries.length ≤ bound n) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (C_d D_d c₁ d₁ : ℕ),
      ∀ n : ℕ,
        let clock' := c₁ * (n + pkLen n + 1) ^ d₁
        let dlAdv := F.schnorrConcreteForkingAdversary machine' width clock' (q n + bound n)
          (pkLen n)
        ComputesInTimeOn F.encDiscreteLogInput encBits
          (fun (n', d', pk') =>
            C_d * (n' + (F.encDesc d').length + pk'.length + clock' + (q n + bound n) +
              pkLen n + 1) ^ D_d)
          (fun (n', d', pk') => dlAdv n' (d', pk')) ∧
        IsPPTOn F.encDiscreteLogInput encBits (fun input => dlAdv input.1 input.2) ∧
        Game.succProbability (F.batchSchnorrGame n (description n) (width n) (adv n)) ≤
          ((2 * bound n : ℕ) : ℝ≥0) * PrimeOrderGroupFamily.schnorrConcreteError
              (q n + bound n) n (width n)
            (Game.succProbability
              (F.discreteLogGame (fun _ => PMF.pure (description n)) dlAdv n)) +
            ((F.order (description n) : ℝ≥0)⁻¹ + (bound n : ℝ≥0) / (2 ^ n : ℝ≥0)) := by
  obtain ⟨k', Control', hfin', m', C_d, D_d, c₁, d₁, hcore⟩ :=
    F.exists_batchToSingleSchnorr_uniform_discreteLog hwidth hcap hwq hpk hcomp hcap_le hq hbound
  refine ⟨k', Control', hfin', m', C_d, D_d, c₁, d₁, fun n => ?_⟩
  obtain ⟨htime, hppt, hsingle⟩ := hcore n
  have hbatch := F.succProbability_batchSchnorrGame_le n (description n) (width n) (bound n)
    (adv n) fun keys hk entries st hmem =>
      F.schnorrKeyGen_length_le_and_logged_bound (hpk n) (hbound n) hk hmem
  exact ⟨htime, hppt,
    hbatch.trans (add_le_add (mul_le_mul_of_nonneg_left hsingle (by positivity)) le_rfl)⟩

end DecodablePrimeOrderGroupFamily

/-! ### 3. Unconditional `0`-query soundness tightness witnesses and `SuccWithin` refutations -/

/-- `0`-query constant Schnorr batch forger outputting
`[⟨pk, msg, encProd encBits encBits (R0, [])⟩]`, making zero signing and zero random-oracle
queries on every key. -/
@[expose] def batchSchnorrZeroSigForger (R0 msg : List Bool) :
    ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry) :=
  fun _ pk => pure [⟨pk, msg, encProd encBits encBits (R0, [])⟩]

/-- `batchSchnorrZeroSigForger` issues zero external queries on every parameter and key. -/
theorem isQueryBounded_batchSchnorrZeroSigForger (R0 msg : List Bool) (n : ℕ) (pk : List Bool) :
    (batchSchnorrZeroSigForger R0 msg n pk).IsQueryBounded 0 :=
  .pure _ 0

/-- `batchSchnorrZeroSigForger` is uniform strict oracle PPT (`ComputableInPolyTime`). -/
theorem isOraclePPT_batchSchnorrZeroSigForger (R0 msg : List Bool) :
    IsOraclePPT (encList encWordSchnorrBatchEntry) (batchSchnorrZeroSigForger R0 msg) := by
  realize_ppt [batchSchnorrZeroSigForger]

/-- `0`-query constant shared-PK BLS batch forger outputting `[⟨msg, sig0⟩]`, making zero signing
and zero random-oracle queries on every key. -/
@[expose] def batchBLSZeroSigForger (sig0 msg : List Bool) :
    ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry) :=
  fun _ _ => pure [⟨msg, sig0⟩]

/-- `batchBLSZeroSigForger` issues zero external queries on every parameter and key. -/
theorem isQueryBounded_batchBLSZeroSigForger (sig0 msg : List Bool) (n : ℕ) (pk : List Bool) :
    (batchBLSZeroSigForger sig0 msg n pk).IsQueryBounded 0 :=
  .pure _ 0

/-- `batchBLSZeroSigForger` is uniform strict oracle PPT (`ComputableInPolyTime`). -/
theorem isOraclePPT_batchBLSZeroSigForger (sig0 msg : List Bool) :
    IsOraclePPT (encList encWordBLSBatchEntry) (batchBLSZeroSigForger sig0 msg) := by
  realize_ppt [batchBLSZeroSigForger]

section SharpnessHelpers

private theorem inv_order_sub_le_of_zero {q n : ℕ} [NeZero q] {sample : ProbComp ℕ}
    (hadv : ∀ k : ZMod q → Game,
      Game.advantage ((ProbComp.eval sample).bind fun w => k (w : ZMod q))
        ((PMF.uniformOfFintype (ZMod q)).bind k) ≤ 1 / 2 ^ n)
    (k : ZMod q → Game) (hk0 : k 0 = PMF.pure true) :
    (q : ℝ≥0)⁻¹ - (1 / 2 ^ n : ℝ≥0) ≤
      Game.succProbability ((ProbComp.eval sample).bind fun w => k (w : ZMod q)) := by
  have hunif : (q : ℝ≥0∞)⁻¹ ≤ ((PMF.uniformOfFintype (ZMod q)).bind k) true := by
    rw [PMF.bind_apply]
    have hterm : (q : ℝ≥0∞)⁻¹ ≤ (PMF.uniformOfFintype (ZMod q) (0 : ZMod q)) * k 0 true := by
      simp [PMF.uniformOfFintype_apply, hk0]
    exact hterm.trans (le_tsum (fun a => (PMF.uniformOfFintype (ZMod q) a) * k a true) 0)
  have hunifNN : (q : ℝ≥0)⁻¹ ≤ Game.succProbability ((PMF.uniformOfFintype (ZMod q)).bind k) := by
    rw [Game.le_succProbability_iff_le_apply_true,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne q)), ENNReal.coe_natCast]
    exact hunif
  have hadvR : |((Game.succProbability
        ((ProbComp.eval sample).bind fun w => k (w : ZMod q))) : ℝ) -
      Game.succProbability ((PMF.uniformOfFintype (ZMod q)).bind k)| ≤ 1 / 2 ^ n := by
    rw [← Game.coe_advantage]
    exact_mod_cast hadv k
  rw [← NNReal.coe_le_coe]
  by_cases hle : (q : ℝ≥0)⁻¹ ≤ (1 / 2 ^ n : ℝ≥0)
  · rw [tsub_eq_zero_of_le hle, NNReal.coe_zero]
    exact NNReal.coe_nonneg _
  · rw [NNReal.coe_sub (le_of_not_ge hle)]
    have hunifR : ((q : ℝ≥0)⁻¹ : ℝ) ≤
        Game.succProbability ((PMF.uniformOfFintype (ZMod q)).bind k) :=
      NNReal.coe_mono hunifNN
    have hsub : ((q : ℝ≥0)⁻¹ : ℝ) - (1 / 2 ^ n : ℝ) ≤
        (Game.succProbability ((ProbComp.eval sample).bind fun w => k (w : ZMod q)) : ℝ) := by
      linarith [(abs_le.mp hadvR).1]
    simpa [NNReal.coe_inv, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat,
      NNReal.coe_natCast] using hsub

private theorem bind_bind_bind_comm {α β γ δ : Type*} (μ : PMF α) (ν : α → PMF β)
    (ξ : PMF γ) (f : α → β → γ → PMF δ) :
    (μ.bind fun a => (ν a).bind fun b => ξ.bind fun c => f a b c) =
      ξ.bind fun c => μ.bind fun a => (ν a).bind fun b => f a b c := by
  have h1 : ∀ a, ((ν a).bind fun b => ξ.bind fun c => f a b c) =
      ξ.bind fun c => (ν a).bind fun b => f a b c := fun a => PMF.bind_comm _ _ _
  simp_rw [h1]
  exact PMF.bind_comm _ _ _

end SharpnessHelpers

namespace DecodablePrimeOrderGroupFamily

private theorem batchSchnorrCheck_zeroSig_of_weight_zero (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (u : F.Carrier d) (msg c : List Bool) {w : ℕ}
    (hw : (w : ZMod (F.order d)) = 0) :
    F.batchSchnorrCheck d [⟨F.encode d u, msg, encProd encBits encBits (F.encode d 0, [])⟩]
      [c] [w] = true := by
  let pk := F.encode d u
  let R0 := F.encode d 0
  let sig := encProd encBits encBits (R0, [])
  have hdec : (Decoder.bits.pair Decoder.bits).decode sig = (R0, []) :=
    (Decoder.bits.pair Decoder.bits).decode_enc (R0, [])
  have hpkElem : F.isElem (d, pk) = true := F.isElem_encode d u
  have hR0Elem : F.isElem (d, R0) = true := F.isElem_encode d 0
  have hwc : (((w * ofBits c) % F.order d : ℕ) : ZMod (F.order d)) = 0 := by
    rw [ZMod.natCast_mod, Nat.cast_mul, hw, zero_mul]
  have hLHS : F.smul (d, (0 + w * ofBits ([] : List Bool)) % F.order d,
      F.encode d (F.generator d)) = R0 := by
    change F.smul (d, (0 + w * 0) % F.order d, F.encode d (F.generator d)) = R0
    simp only [mul_zero, add_zero, Nat.zero_mod, F.smul_encode, Nat.cast_zero, zero_smul]
    rfl
  have hRHS : F.add (d, R0, F.add (d, F.smul (d, w, R0),
      F.smul (d, (w * ofBits c) % F.order d, pk))) = R0 := by
    simp only [R0, pk, F.smul_encode, F.add_encode, smul_zero, hwc, zero_smul, add_zero]
  simp only [DecodablePrimeOrderGroupFamily.batchSchnorrCheck, pk, R0, sig, hdec, hpkElem,
    hR0Elem, List.zip_cons_cons, List.zip_nil_right, List.length_singleton, decide_true,
    List.all_cons, List.all_nil, Bool.and_self, Bool.true_and, List.foldl_cons, List.foldl_nil,
    ite_true]
  exact beq_iff_eq.mpr (hLHS.trans hRHS.symm)

/-- **Sharp `0`-query `(2 ^ ℓ)⁻¹` soundness lower bound for `batchSchnorrSmallGame`:** across every
prime-order group family `F`, parameter `n`, group `d`, challenge width `m`, and weight length `ℓ`,
the `0`-query constant forger `batchSchnorrZeroSigForger (F.encode d 0) msg` wins with
probability at least `(2 ^ ℓ : ℝ≥0)⁻¹`. -/
theorem inv_pow_le_succProbability_batchSchnorrSmallGame_zeroSig
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m ℓ : ℕ) (msg : List Bool) :
    (2 ^ ℓ : ℝ≥0)⁻¹ ≤ Game.succProbability
      (F.batchSchnorrSmallGame n d m ℓ (batchSchnorrZeroSigForger (F.encode d 0) msg n)) := by
  rw [Game.le_succProbability_iff_le_apply_true, ENNReal.coe_inv (by positivity),
    show ((2 ^ ℓ : ℝ≥0) : ℝ≥0∞) = ((2 ^ ℓ : ℕ) : ℝ≥0∞) from by push_cast; rfl]
  simp only [DecodablePrimeOrderGroupFamily.batchSchnorrSmallGame, batchSchnorrZeroSigForger,
    runLoggedForger, routeWordProgram, PrimeOrderGroupFamily.eval_schnorrSigKeyGen,
    DecodablePrimeOrderGroupFamily.batchVerifySchnorrWordSmall, List.length_singleton,
    OracleComp.replicate, List.replicate_succ, List.replicate_zero, List.mapM_cons, List.mapM_nil,
    runWith_norm, pmf_norm, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, List.contains_nil, Bool.not_false, Bool.and_true, Bool.or_false,
    beq_self_eq_true]
  refine Probability.PMF.le_bind_apply_on_support _ fun α _ => ?_
  refine Probability.PMF.le_bind_apply_on_support _ fun ⟨c, _⟩ _ => ?_
  dsimp only
  rw [BitString.eval_sampleList, PMF.bind_apply]
  have hzero : F.batchSchnorrCheck d
      [⟨F.encode d ((α : ZMod (F.order d)) • F.generator d), msg,
        encProd encBits encBits (F.encode d 0, [])⟩]
      [List.take m (List.ofFn c)] [ofBits (List.replicate ℓ false)] = true :=
    F.batchSchnorrCheck_zeroSig_of_weight_zero d
      ((α : ZMod (F.order d)) • F.generator d) msg _ (by simp [ofBits_replicate_false])
  have hunif : ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ ≤ (BitString.uniformList ℓ) (List.replicate ℓ false) := by
    rw [BitString.uniformList, ← List.ofFn_const ℓ false]
    simpa [PMF.uniformOfFintype_apply] using
      Probability.PMF.le_map_apply (PMF.uniformOfFintype (Fin ℓ → Bool)) List.ofFn
        (fun _ : Fin ℓ => false)
  have hterm : (BitString.uniformList ℓ) (List.replicate ℓ false) =
      (BitString.uniformList ℓ) (List.replicate ℓ false) *
        (PMF.pure (F.batchSchnorrCheck d
          [⟨F.encode d ((α : ZMod (F.order d)) • F.generator d), msg,
            encProd encBits encBits (F.encode d 0, [])⟩]
          [List.take m (List.ofFn c)] [ofBits (List.replicate ℓ false)])) true := by
    rw [PMF.pure_apply, hzero]
    simp only [↓reduceIte, mul_one]
  exact hunif.trans (hterm.trans_le (le_tsum (fun a => (BitString.uniformList ℓ) a *
    (PMF.pure (F.batchSchnorrCheck d
      [⟨F.encode d ((α : ZMod (F.order d)) • F.generator d), msg,
        encProd encBits encBits (F.encode d 0, [])⟩]
      [List.take m (List.ofFn c)] [ofBits a])) true) (List.replicate ℓ false)))

/-- **Concrete `Game.SuccWithin` refutation for `batchSchnorrSmallGame`:** any resource predicate
`Within` admitting the `0`-query strict-PPT forger
`batchSchnorrZeroSigForger (F.encode d₀ 0) msg` at `(n, r)` cannot satisfy `Game.SuccWithin` at any
threshold `ε n r < (2 ^ ℓ n)⁻¹`. -/
theorem not_batchSchnorrSmall_succWithin_of_lt (F : DecodablePrimeOrderGroupFamily)
    (description : ℕ → F.Desc) (width weightBits : ℕ → ℕ)
    {Resource : Type*} {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (msg : List Bool)
    (hw : Within n r (batchSchnorrZeroSigForger (F.encode (description n) 0) msg))
    (hε : ε n r < (2 ^ weightBits n : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
        (fun A k => F.batchSchnorrSmallGame k (description k) (width k) (weightBits k) (A k))
        Within ε :=
  Game.SuccWithin.not_of_lt n r (batchSchnorrZeroSigForger (F.encode (description n) 0) msg) hw
    (lt_of_lt_of_le hε
      (F.inv_pow_le_succProbability_batchSchnorrSmallGame_zeroSig n (description n) (width n)
        (weightBits n) msg))

/-- **Sharp `0`-query `(F.order d)⁻¹ - 2 ^ (-n)` soundness lower bound for `batchSchnorrGame`:**
across every `F`, `n`, `d`, `m`, and `msg`, `batchSchnorrZeroSigForger (F.encode d 0) msg` wins
full-scalar `batchSchnorrGame` with probability at least `(F.order d)⁻¹ - 1 / 2 ^ n`. -/
theorem inv_order_sub_le_succProbability_batchSchnorrGame_zeroSig
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ) (msg : List Bool) :
    (F.order d : ℝ≥0)⁻¹ - (1 / 2 ^ n : ℝ≥0) ≤ Game.succProbability
      (F.batchSchnorrGame n d m (batchSchnorrZeroSigForger (F.encode d 0) msg n)) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let g : ZMod (F.order d) → Game := fun w =>
    (ProbComp.eval (F.sampleExp n d)).bind fun (α : ℕ) =>
      ((oracle (BitString m)
          (⟨F.encode d ((α : ZMod (F.order d)) • F.generator d), msg,
            encProd encBits encBits (F.encode d 0, [])⟩ : WordSchnorrBatchEntry).hashKey).run
          []).bind fun p =>
        PMF.pure (F.batchSchnorrCheck d
          [⟨F.encode d ((α : ZMod (F.order d)) • F.generator d), msg,
            encProd encBits encBits (F.encode d 0, [])⟩]
          [List.take m (List.ofFn p.1)] [w.val])
  have hg0 : g 0 = PMF.pure true := by
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun α _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨c, _⟩ _ => ?_
    rw [F.batchSchnorrCheck_zeroSig_of_weight_zero d
      ((α : ZMod (F.order d)) • F.generator d) msg _ (by simp)]
  have heq : F.batchSchnorrGame n d m (batchSchnorrZeroSigForger (F.encode d 0) msg n) =
      (ProbComp.eval (F.sampleExp n d)).bind fun w => g (w : ZMod (F.order d)) := by
    have hchk : ∀ (α : ℕ) (c : BitString m) (w : ℕ),
        F.batchSchnorrCheck d
            [⟨F.encode d ((α : ZMod (F.order d)) • F.generator d), msg,
              encProd encBits encBits (F.encode d 0, [])⟩]
            [List.take m (List.ofFn c)] [w] =
          F.batchSchnorrCheck d
            [⟨F.encode d ((α : ZMod (F.order d)) • F.generator d), msg,
              encProd encBits encBits (F.encode d 0, [])⟩]
            [List.take m (List.ofFn c)] [(w : ZMod (F.order d)).val] := by
      intro α c w
      -- `batchSchnorrCheck` depends only on `w % F.order d` in both `zSum` and `rhsSum`.
      have hmod : (w : ZMod (F.order d)).val = w % F.order d := ZMod.val_natCast _ w
      simp only [DecodablePrimeOrderGroupFamily.batchSchnorrCheck, List.zip_cons_cons,
        List.zip_nil_right, List.foldl_cons, List.foldl_nil, hmod]
      have hsm1 : F.smul (d, w % F.order d,
          ((Decoder.bits.pair Decoder.bits).decode
            (encProd encBits encBits (F.encode d 0, []))).1) =
          F.smul (d, w, ((Decoder.bits.pair Decoder.bits).decode
            (encProd encBits encBits (F.encode d 0, []))).1) := by
        rw [(Decoder.bits.pair Decoder.bits).decode_enc]
        simp only [F.smul_encode, ZMod.natCast_mod]
      have hmul : (w % F.order d * ofBits (List.take m (List.ofFn c))) % F.order d =
          (w * ofBits (List.take m (List.ofFn c))) % F.order d := Nat.mod_mul_mod _ _ _
      simp only [hsm1, hmul]
      have h0b : ofBits ([] : List Bool) = 0 := rfl
      rw [(Decoder.bits.pair Decoder.bits).decode_enc]
      simp [h0b]
    simp only [DecodablePrimeOrderGroupFamily.batchSchnorrGame, batchSchnorrZeroSigForger,
      runLoggedForger, routeWordProgram, PrimeOrderGroupFamily.eval_schnorrSigKeyGen,
      DecodablePrimeOrderGroupFamily.batchVerifySchnorrWord, List.length_singleton,
      OracleComp.replicate, List.replicate_succ, List.replicate_zero, List.mapM_cons, List.mapM_nil,
      runWith_norm, pmf_norm, List.map_nil, List.all_cons, List.all_nil, List.any_cons,
      List.any_nil, List.contains_nil, Bool.not_false, Bool.and_true, Bool.or_false,
      beq_self_eq_true]
    rw [bind_bind_bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun w _ =>
      PMF.bind_congr_on_support _ _ _ fun α _ =>
        PMF.bind_congr_on_support _ _ _ fun c _ => by
          exact congrArg PMF.pure (hchk α c.1 w)
  rw [heq]
  exact inv_order_sub_le_of_zero (F.advantage_bind_sampleExp_le n d) g hg0

/-- **Concrete `Game.SuccWithin` refutation for `batchSchnorrGame`:** any resource predicate
`Within` admitting `batchSchnorrZeroSigForger (F.encode (description n) 0) msg` at `(n, r)` cannot
satisfy `Game.SuccWithin` at any threshold `ε n r < (F.order (description n))⁻¹ - 1 / 2 ^ n`. -/
theorem not_batchSchnorr_succWithin_of_lt (F : DecodablePrimeOrderGroupFamily)
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    {Resource : Type*} {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (msg : List Bool)
    (hw : Within n r (batchSchnorrZeroSigForger (F.encode (description n) 0) msg))
    (hε : ε n r < (F.order (description n) : ℝ≥0)⁻¹ - (1 / 2 ^ n : ℝ≥0)) :
    ¬ Game.SuccWithin
        (fun A k => F.batchSchnorrGame k (description k) (width k) (A k)) Within ε :=
  Game.SuccWithin.not_of_lt n r (batchSchnorrZeroSigForger (F.encode (description n) 0) msg) hw
    (lt_of_lt_of_le hε
      (F.inv_order_sub_le_succProbability_batchSchnorrGame_zeroSig n (description n) (width n)
        msg))

end DecodablePrimeOrderGroupFamily

namespace DecodablePairingGroupFamily

private theorem batchBLSCheckShared_zeroSig_of_weight_zero (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (u : P.G₁.Carrier d) (msg h : List Bool) {w : ℕ}
    (hh : P.isElem₀ (d, h) = true) (hw : (w : ZMod (P.G₀.order d)) = 0) :
    P.batchBLSCheckShared d (P.G₁.encode d u) [⟨msg, P.G₀.encode d 0⟩] [h] [w] = true := by
  obtain ⟨hEl, _, hhEnc⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem hh
  let hEl0 : P.G₀.Carrier d := hEl
  have hhEnc0 : P.G₀.encode d hEl0 = h := hhEnc
  have hs0 : P.isElem₀ (d, P.G₀.encode d (0 : P.G₀.Carrier d)) = true :=
    DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d (0 : P.G₀.Carrier d)
  have haggSig : P.G₀.add (d, P.G₀.encode d 0, P.G₀.smul (d, w, P.G₀.encode d 0)) =
      P.G₀.encode d 0 := by
    simp only [P.G₀.smul_encode, P.G₀.add_encode, smul_zero, add_zero]
  have haggHash : P.G₀.add (d, P.G₀.encode d 0, P.G₀.smul (d, w, h)) = P.G₀.encode d 0 := by
    rw [← hhEnc0, P.G₀.smul_encode, P.G₀.add_encode, hw, zero_smul, add_zero]
  simp only [DecodablePairingGroupFamily.batchBLSCheckShared, List.zip_cons_cons,
    List.zip_nil_right, List.length_singleton, decide_true, List.all_cons, List.all_nil,
    hs0, hh, Bool.and_self, Bool.true_and, List.foldl_cons, List.foldl_nil, ite_true,
    haggSig, haggHash]
  rw [P.pairEncoded_encode, P.pairEncoded_encode, map_zero, LinearMap.zero_apply,
    LinearMap.zero_apply, beq_self_eq_true]

/-- **Sharp `0`-query `(P.G₀.order d)⁻¹ - 2 ^ (-n)` soundness lower bound for `batchBLSGame`:**
across every pairing family `P`, `n`, `d`, `limit` covering all encoded `G₀` elements, and `msg`,
`batchBLSZeroSigForger (P.G₀.encode d 0) msg` wins `batchBLSGame` with probability at least
`(P.G₀.order d)⁻¹ - 1 / 2 ^ n`. -/
theorem inv_order_sub_le_succProbability_batchBLSGame_zeroSig
    (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (limit : ℕ) (hlim : ∀ h : P.G₀.Carrier d, (P.G₀.encode d h).length ≤ limit)
    (msg : List Bool) :
    (P.G₀.order d : ℝ≥0)⁻¹ - (1 / 2 ^ n : ℝ≥0) ≤ Game.succProbability
      (P.batchBLSGame n d limit (batchBLSZeroSigForger (P.G₀.encode d 0) msg n)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let g : ZMod (P.G₀.order d) → Game := fun w =>
    (ProbComp.eval (P.G₁.toFamily.sampleExp n d)).bind fun (α : ℕ) =>
      ((oracle (P.G₀.Carrier d) msg).run []).bind fun p =>
        PMF.pure (P.batchBLSCheckShared d
          (P.G₁.encode d ((α : ZMod (P.G₀.order d)) • P.G₁.generator d))
          [⟨msg, P.G₀.encode d 0⟩] [List.take limit (P.G₀.encode d p.1)] [w.val])
  have hg0 : g 0 = PMF.pure true := by
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun α _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨h, _⟩ _ => ?_
    dsimp only
    rw [List.take_of_length_le (hlim h)]
    rw [P.batchBLSCheckShared_zeroSig_of_weight_zero d
      ((α : ZMod (P.G₀.order d)) • P.G₁.generator d) msg (P.G₀.encode d h)
      (DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d h)
      (ZMod.natCast_zmod_val (0 : ZMod (P.G₀.order d)))]
  have heq : P.batchBLSGame n d limit (batchBLSZeroSigForger (P.G₀.encode d 0) msg n) =
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun w => g (w : ZMod (P.G₀.order d)) := by
    have hchk : ∀ (α : ℕ) (h : P.G₀.Carrier d) (w : ℕ),
        P.batchBLSCheckShared d
            (P.G₁.encode d ((α : ZMod (P.G₀.order d)) • P.G₁.generator d))
            [⟨msg, P.G₀.encode d 0⟩] [List.take limit (P.G₀.encode d h)] [w] =
          P.batchBLSCheckShared d
            (P.G₁.encode d ((α : ZMod (P.G₀.order d)) • P.G₁.generator d))
            [⟨msg, P.G₀.encode d 0⟩] [List.take limit (P.G₀.encode d h)]
            [(w : ZMod (P.G₀.order d)).val] := by
      intro α h w
      rw [List.take_of_length_le (hlim h)]
      have hs0 : P.isElem₀ (d, P.G₀.encode d (0 : P.G₀.Carrier d)) = true :=
        DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d (0 : P.G₀.Carrier d)
      have hh0 : P.isElem₀ (d, P.G₀.encode d h) = true :=
        DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d h
      simp only [DecodablePairingGroupFamily.batchBLSCheckShared, List.zip_cons_cons,
        List.zip_nil_right, List.foldl_cons, List.foldl_nil, List.length_singleton, hs0, hh0,
        ite_true, P.G₀.smul_encode, ZMod.natCast_zmod_val]
    simp only [DecodablePairingGroupFamily.batchBLSGame, batchBLSZeroSigForger, runLoggedForger,
      routeWordProgram, PrimeOrderGroupFamily.eval_schnorrSigKeyGen,
      PrimeOrderGroupFamily.Companion.toFamily,
      DecodablePairingGroupFamily.batchVerifyBLSWordShared, List.length_singleton,
      OracleComp.replicate, List.replicate_succ, List.replicate_zero, List.mapM_cons,
      List.mapM_nil, runWith_norm, pmf_norm, List.map_nil, List.any_cons, List.any_nil,
      List.contains_nil, Bool.not_false, Bool.and_true, Bool.or_false]
    rw [bind_bind_bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun w _ =>
      PMF.bind_congr_on_support _ _ _ fun α _ =>
        PMF.bind_congr_on_support _ _ _ fun h _ => by
          exact congrArg PMF.pure (hchk α h.1 w)
  rw [heq]
  exact inv_order_sub_le_of_zero (P.G₀.advantage_bind_sampleExp_le n d) g hg0

/-- **Concrete `Game.SuccWithin` refutation for `batchBLSGame`:** any resource predicate `Within`
admitting `batchBLSZeroSigForger (P.G₀.encode (description n) 0) msg` at `(n, r)` cannot satisfy
`Game.SuccWithin` at any threshold `ε n r < (P.G₀.order (description n))⁻¹ - 1 / 2 ^ n`. -/
theorem not_batchBLS_succWithin_of_lt (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    (limit : ℕ → ℕ)
    (hlim : ∀ n (h : P.G₀.Carrier (description n)),
      (P.G₀.encode (description n) h).length ≤ limit n)
    {Resource : Type*} {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (msg : List Bool)
    (hw : Within n r (batchBLSZeroSigForger (P.G₀.encode (description n) 0) msg))
    (hε : ε n r < (P.G₀.order (description n) : ℝ≥0)⁻¹ - (1 / 2 ^ n : ℝ≥0)) :
    ¬ Game.SuccWithin
        (fun A k => P.batchBLSGame k (description k) (limit k) (A k)) Within ε :=
  Game.SuccWithin.not_of_lt n r (batchBLSZeroSigForger (P.G₀.encode (description n) 0) msg) hw
    (lt_of_lt_of_le hε
      (P.inv_order_sub_le_succProbability_batchBLSGame_zeroSig n (description n) (limit n)
        (hlim n) msg))

end DecodablePairingGroupFamily

end Cslib.Crypto
