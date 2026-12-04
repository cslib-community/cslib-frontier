/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PartiallyBlindSig.Scheme
public import CslibFrontier.Crypto.Computational.SchnorrSignature.ForkPass
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Computability.Probabilistic.OracleSimulation
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists

/-!
# Native forking pass for Abe–Okamoto partially blind signatures

This module realizes one native strict-PPT pass of `FiatShamir.forkingProgram` for the static-info
Abe–Okamoto scheme (`pbsWordROMScheme`) over a `PrimeOrderGroupFamily` `F`.

1. **Transcripts, banks, and sampler** (`PbsForkTranscript`, `pbsTranscriptWords`,
   `pbsSampledTranscript`, `pbsSampledSimulate`): `pbsSampledTranscript` samples simulated
   transcripts `(cm, tag, challenge, signature)` in strict PPT using `F.pbsSampleSignerCoins` and
   `BitString.sampleList`, within `3 / 2 ^ n` statistical distance of `pbsWordSimulate`.
2. **Native forking step and pass** (`pbsForkStep`, `pbsForkRun`, `pbsForkFinish`, `pbsForkPass`):
   replays any guarded saved-coin machine `savedWordReplay`, programming simulated signing queries
   at `encPbsHashInput (cm, tag, msg)` and recording fresh hash queries up to the answer bank size,
   certified strict PPT via `IsOraclePPTOn.run_interpret_preprocess`.
3. **Agreement** (`eval_pbsForkPass`): proves exact distributional agreement with `forkRunWords` of
   `OracleComp.forkingAlgorithm` on `FiatShamir.forkingProgram (F.pbsHashPointEmbedding d)
   (F.pbsWordSigma d hm) (F.pbsDecodedForger d A)`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
  Protocols.SigmaProtocol Protocols.ROMSignature
open scoped ENNReal NNReal

instance {G : Type*} [Nonempty G] : Nonempty (CommitPair G) :=
  ⟨⟨Classical.arbitrary G, Classical.arbitrary G⟩⟩

/-- Encoded simulated transcript `(cm, tag, challenge, signature)` for one signing call. -/
structure PbsForkTranscript where
  /-- Reconstructed commitment pair word `(a', b')`. -/
  cm : PbsCommitPairWord
  /-- Encoded public tag word `z`. -/
  tag : List Bool
  /-- Challenge bit-string word. -/
  challenge : List Bool
  /-- Encoded unblinded signature word. -/
  signature : List Bool
  deriving DecidableEq, Inhabited

/-- Framed encoding of `PbsForkTranscript`. -/
enc_structure encPbsForkTranscript : PbsForkTranscript where
  cm : encPbsCommitPairWord, tag : encBits, challenge : encBits, signature : encBits

/-- An entry of the oracle table of one native forking pass. -/
structure PbsForkEntry where
  /-- Encoded random-oracle query point `encPbsHashInput (cm', z, msg)`. -/
  point : List Bool
  /-- Reply challenge word at `point`. -/
  challenge : List Bool
  /-- `0` for signing-programmed entries, `i + 1` for the pass's `i`-th fresh query. -/
  tag : ℕ

/-- Framed encoding of `PbsForkEntry`. -/
enc_structure encPbsForkEntry : PbsForkEntry where
  point : encBits, challenge : encBits, tag : encUnary

/-- State of one native partially blind signature forking pass. -/
structure PbsForkState where
  /-- Programmed and queried oracle entries, newest first. -/
  table : List PbsForkEntry
  /-- Messages signed during this pass, newest first. -/
  log : List (List Bool)
  /-- Number of fresh random-oracle queries consumed. -/
  count : ℕ
  /-- Total number of handled calls (transcripts consumed). -/
  used : ℕ

/-- Framed encoding of `PbsForkState`. -/
enc_structure encPbsForkState : PbsForkState where
  table : (encList encPbsForkEntry), log : (encList encBits), count : encUnary, used : encUnary

/-- Presampled simulated transcripts and challenge answers for one pass. -/
structure PbsForkBanks where
  /-- Simulated transcripts, one consumed per oracle call. -/
  transcripts : List PbsForkTranscript
  /-- Challenge words, one consumed per fresh random-oracle query. -/
  answers : List (List Bool)

/-- Framed encoding of `PbsForkBanks`. -/
enc_structure encPbsForkBanks : PbsForkBanks where
  transcripts : (encList encPbsForkTranscript), answers : (encList encBits)

/-- Input of one native forking pass. -/
structure PbsForkPassInput where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Encoded `(pk, z)` pair word passed to the forger. -/
  publicKey : List Bool
  /-- Guarded saved coin tape of the forger. -/
  tape : List Bool
  /-- Presampled transcript and answer banks. -/
  banks : PbsForkBanks

/-- Framed encoding of `PbsForkPassInput`. -/
enc_structure encPbsForkPassInput : PbsForkPassInput where
  secParam : encUnary, publicKey : encBits, tape : encBits, banks : encPbsForkBanks

/-! ### Simulated transcripts -/

/-- Canonical word encoding of a typed `pbsWordSigma` transcript. -/
@[expose] def pbsTranscriptWords (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ} :
    ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord) →
      PbsForkTranscript
  | ((z, cm), chal, sig) =>
    ⟨F.toPbsCommitPairWord d cm, F.encode d z, List.ofFn chal, encPbsSignatureWord sig⟩

/-- Strict-PPT sampler of simulated `PbsForkTranscript` on public `(pk, z)` word pair. -/
@[expose] noncomputable def pbsSampledTranscript (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (pkz : List Bool) (w : ℕ) : ProbComp PbsForkTranscript := do
  let sc ← F.pbsSampleSignerCoins n d
  let eps ← BitString.sampleList w
  let (pk, z) := (Decoder.bits.pair Decoder.bits).decode pkz
  let q := F.order d
  let delta := ((ofBits eps + (q - ofBits sc.s % q)) % q).bits
  let sigW : PbsSignatureWord := ⟨sc.u, sc.s, sc.d, delta⟩
  return ⟨F.pbsReconCommitWord d pk z sigW, z, eps, encPbsSignatureWord sigW⟩

/-- `pbsSampledTranscript` is uniform strict PPT. -/
theorem isPPTOn_pbsSampledTranscript (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encBits encUnary))) encPbsForkTranscript
      (fun p => pbsSampledTranscript F p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let S0 := encProd encUnary (encProd F.encDesc (encProd encBits encUnary))
  let S1 := encProd S0 encPbsSignerCoinsWord
  let S2 := encProd S1 encBits
  have pn0 : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool × ℕ => p.1) S0 encUnary :=
    ComputableInPolyTime.fst _ _
  have p_tl1 : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool × ℕ => p.2) S0
      (encProd F.encDesc (encProd encBits encUnary)) :=
    ComputableInPolyTime.snd _ _
  have pd0 : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool × ℕ => p.2.1) S0 F.encDesc :=
    (ComputableInPolyTime.fst _ _).comp p_tl1
  have p_tl2 : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool × ℕ => p.2.2) S0
      (encProd encBits encUnary) :=
    (ComputableInPolyTime.snd _ _).comp p_tl1
  have ppkz0 := (ComputableInPolyTime.fst encBits encUnary).comp p_tl2
  have pw0 := (ComputableInPolyTime.snd encBits encUnary).comp p_tl2
  have hsc : IsPPTOn S0 encPbsSignerCoinsWord
      (fun p => (fun input : ℕ × F.Desc => F.pbsSampleSignerCoins input.1 input.2)
        (p.1, p.2.1)) :=
    F.isPPTOn_pbsSampleSignerCoins.preprocess (pn0.prod pd0)
  have heps : IsPPTOn S1 encBits (fun p => BitString.sampleList p.1.2.2.2) :=
    (pw0.comp (ComputableInPolyTime.fst S0 encPbsSignerCoinsWord)).sampleList
  have p0_2 := (ComputableInPolyTime.fst S0 encPbsSignerCoinsWord).comp
    (ComputableInPolyTime.fst S1 encBits)
  have psc2 := (ComputableInPolyTime.snd S0 encPbsSignerCoinsWord).comp
    (ComputableInPolyTime.fst S1 encBits)
  have peps2 := ComputableInPolyTime.snd S1 encBits
  have hdec := (Decoder.bits.pair Decoder.bits).computableInPolyTime.comp (ppkz0.comp p0_2)
  have hpk := (ComputableInPolyTime.fst encBits encBits).comp hdec
  have hz := (ComputableInPolyTime.snd encBits encBits).comp hdec
  have hq := F.computableInPolyTime_order.comp (pd0.comp p0_2)
  have hu := (by fun_prop : ComputableInPolyTime PbsSignerCoinsWord.u
    encPbsSignerCoinsWord encBits).comp psc2
  have hs := (by fun_prop : ComputableInPolyTime PbsSignerCoinsWord.s
    encPbsSignerCoinsWord encBits).comp psc2
  have hd_sc := (by fun_prop : ComputableInPolyTime PbsSignerCoinsWord.d
    encPbsSignerCoinsWord encBits).comp psc2
  have hdelta : ComputableInPolyTime
      (fun p : ((ℕ × F.Desc × List Bool × ℕ) × PbsSignerCoinsWord) × List Bool =>
        ((ofBits p.2 + (F.order p.1.1.2.1 - ofBits p.1.2.s % F.order p.1.1.2.1)) %
          F.order p.1.1.2.1).bits) S2 encBits :=
    ComputableInPolyTime.natBits.comp (.binary_mod'
      (.binary_add' (ComputableInPolyTime.bitsToNat.comp peps2)
        (.binary_sub' hq (.binary_mod' (ComputableInPolyTime.bitsToNat.comp hs) hq))) hq)
  have hsig : ComputableInPolyTime _ S2 encPbsSignatureWord :=
    encPbsSignatureWord_mk_polyTime hu hs hd_sc hdelta
  have hcm := F.computableInPolyTime_pbsReconCommitWord (pd0.comp p0_2) hpk hz hsig
  have hsigBits := ComputableInPolyTime.encoding_comp (output := encPbsSignatureWord) hsig
  have hret := encPbsForkTranscript_mk_polyTime hcm hz peps2 hsigBits
  exact hsc.bind_with (heps.bind_with hret.isPPTOn)

/-- Typed simulator law induced by `pbsSampleSignerCoins`. -/
@[expose] noncomputable def pbsSampledSimulate (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {m : ℕ} (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d × F.Carrier d) (eps : BitString m) :
    PMF ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) :=
  (ProbComp.eval (F.pbsSampleSignerCoins n d)).map fun scW =>
    let sc := F.decodePbsSignerCoins d scW
    let delta := F.challengeEmbedding d hm eps - sc.s
    let sig : Protocols.PartiallyBlindSig.Signature (F.order d) := ⟨sc.u, sc.s, sc.d, delta⟩
    ((y.2, reconCommit (F.generator d) y.1 y.2 sig), F.toPbsSignatureWord d sig)

/-- `pbsSampledSimulate` conversations stay within `3 / 2 ^ n` of `pbsWordSimulate`. -/
theorem closeTo_simulateConversation_pbsSampledSimulate (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d × F.Carrier d) :
    CloseTo (simulateConversation (F.pbsWordSimulate d hm) y)
      (simulateConversation (pbsSampledSimulate F n d hm) y) (3 / 2 ^ n : ℝ≥0) := by
  unfold simulateConversation
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine CloseTo.bind_right _ fun eps _ => CloseTo.bind_left ?_ _
  let f : PbsSignerCoinsWord → (F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord :=
    fun scW =>
      let sc := F.decodePbsSignerCoins d scW
      let delta := F.challengeEmbedding d hm eps - sc.s
      let sig : Protocols.PartiallyBlindSig.Signature (F.order d) := ⟨sc.u, sc.s, sc.d, delta⟩
      ((y.2, reconCommit (F.generator d) y.1 y.2 sig), F.toPbsSignatureWord d sig)
  have h := (F.closeTo_pbsSampleSignerCoins n d).map f
  simpa only [pbsWordSimulate, pbsSampledSimulate, f, PMF.map_comp, Function.comp_def,
    decodePbsSignerCoins_toWord] using h

private theorem toPbsSignatureWord_mem_pbsSampleSignerCoins (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) (c : BitString m)
    {scW : PbsSignerCoinsWord}
    (hsc : scW ∈ (ProbComp.eval (F.pbsSampleSignerCoins n d)).support) :
    F.toPbsSignatureWord d
      ⟨(F.decodePbsSignerCoins d scW).u, (F.decodePbsSignerCoins d scW).s,
        (F.decodePbsSignerCoins d scW).d,
        F.challengeEmbedding d hm c - (F.decodePbsSignerCoins d scW).s⟩ =
      ⟨scW.u, scW.s, scW.d,
        ((ofBits (List.ofFn c) + (F.order d - ofBits scW.s % F.order d)) %
          F.order d).bits⟩ := by
  simp only [pbsSampleSignerCoins, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsc
  obtain ⟨u, _, s, _, dv, _, rfl⟩ := hsc
  have hsub : ((F.challengeEmbedding d hm c - (s : ZMod (F.order d))).val).bits =
      ((ofBits (List.ofFn c) + (F.order d - s % F.order d)) % F.order d).bits := by
    have hmod : (ofBits (List.ofFn c) + (F.order d - s % F.order d)) % F.order d =
        (F.challengeEmbedding d hm c - (s : ZMod (F.order d))).val := by
      rw [← ZMod.val_natCast (n := F.order d), Nat.cast_add,
        ZMod.natCast_sub_mod_eq_neg, ← sub_eq_add_neg]
      rfl
    exact congrArg Nat.bits hmod.symm
  ext <;> simp [toPbsSignatureWord, decodePbsSignerCoins, encScalar, encNat_apply,
    ZMod.val_natCast, ofBits_bits, hsub]

/-- Canonical `pbsSampledTranscript` matches `pbsTranscriptWords` of simulated conversations. -/
theorem eval_pbsSampledTranscript (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d × F.Carrier d) :
    ProbComp.eval (pbsSampledTranscript F n d
        (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) m) =
      (simulateConversation (pbsSampledSimulate F n d hm) y).map (pbsTranscriptWords F d) := by
  have heps : ProbComp.eval (BitString.sampleList m) =
      (PMF.uniformOfFintype (BitString m)).map List.ofFn :=
    BitString.eval_sampleList m
  have hlhs : ProbComp.eval (pbsSampledTranscript F n d
        (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) m) =
      (ProbComp.eval (F.pbsSampleSignerCoins n d)).bind fun scW =>
        (PMF.uniformOfFintype (BitString m)).map fun c =>
          let delta := ((ofBits (List.ofFn c) + (F.order d - ofBits scW.s % F.order d)) %
            F.order d).bits
          let sigW : PbsSignatureWord := ⟨scW.u, scW.s, scW.d, delta⟩
          (⟨F.pbsReconCommitWord d (F.encode d y.1) (F.encode d y.2) sigW, F.encode d y.2,
            List.ofFn c, encPbsSignatureWord sigW⟩ : PbsForkTranscript) := by
    simp only [pbsSampledTranscript, encPbsKeyPairWord, Decoder.decode_enc, ProbComp.eval_bind,
      ProbComp.eval_pure, heps, PMF.bind_map, Function.comp_def]
    congr 1 with scW
  have hrhs : (simulateConversation (pbsSampledSimulate F n d hm) y).map
        (pbsTranscriptWords F d) =
      (ProbComp.eval (F.pbsSampleSignerCoins n d)).bind fun scW =>
        (PMF.uniformOfFintype (BitString m)).map fun c =>
          let sc := F.decodePbsSignerCoins d scW
          let delta := F.challengeEmbedding d hm c - sc.s
          let sig : Protocols.PartiallyBlindSig.Signature (F.order d) :=
            ⟨sc.u, sc.s, sc.d, delta⟩
          (⟨F.toPbsCommitPairWord d (reconCommit (F.generator d) y.1 y.2 sig), F.encode d y.2,
            List.ofFn c,
            encPbsSignatureWord (F.toPbsSignatureWord d sig)⟩ : PbsForkTranscript) := by
    unfold simulateConversation pbsSampledSimulate
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_map,
      PMF.pure_map, Function.comp_def]
    exact PMF.bind_comm _ _ _
  rw [hlhs, hrhs]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun scW hscW => ?_
  congr 1 with c
  have hsig := toPbsSignatureWord_mem_pbsSampleSignerCoins F n d hm c hscW
  dsimp only
  rw [F.pbsReconCommitWord_encode d y.1 y.2, ← hsig, F.decodePbsSignature_toWord]

/-! ### Native step and run -/

/-- One step of the native forking pass. Signing calls program
`encPbsHashInput (tr.cm, tr.tag, msg)` with `tr.challenge`, log `msg`, and return `tr.signature`.
Hash calls return cached values or consume the next answer from `banks.answers`. Every call
increments `used`. -/
@[expose] def pbsForkStep (banks : PbsForkBanks) (request : Bool × List Bool)
    (state : PbsForkState) : List Bool × PbsForkState :=
  let (hash, word) := request
  if hash then
    match state.table.find? (fun entry => entry.point == word) with
    | some entry => (entry.challenge, { state with used := state.used + 1 })
    | none =>
      match banks.answers[state.count]? with
      | some challenge =>
        (challenge, ⟨⟨word, challenge, state.count + 1⟩ :: state.table, state.log,
          state.count + 1, state.used + 1⟩)
      | none => ([], { state with used := state.used + 1 })
  else
    let tr := banks.transcripts.getD state.used default
    (tr.signature,
      ⟨⟨encPbsHashInput (tr.cm, tr.tag, word), tr.challenge, 0⟩ :: state.table,
        word :: state.log, state.count, state.used + 1⟩)

private abbrev StepInput := PbsForkBanks × (Bool × List Bool) × PbsForkState

private abbrev encStepInput : StepInput ↪ List Bool :=
  encProd encPbsForkBanks (encProd (encProd encBool encBits) encPbsForkState)

private def forkSignFrom (p : StepInput × PbsForkTranscript) : List Bool × PbsForkState :=
  (p.2.signature,
    ⟨⟨encPbsHashInput (p.2.cm, p.2.tag, p.1.2.1.2), p.2.challenge, 0⟩ :: p.1.2.2.table,
      p.1.2.1.2 :: p.1.2.2.log, p.1.2.2.count, p.1.2.2.used + 1⟩)

private def forkFreshFrom (p : StepInput × List Bool) : List Bool × PbsForkState :=
  (p.2, ⟨⟨p.1.2.1.2, p.2, p.1.2.2.count + 1⟩ :: p.1.2.2.table, p.1.2.2.log,
    p.1.2.2.count + 1, p.1.2.2.used + 1⟩)

private def forkSkipWith (p : StepInput × List Bool) : List Bool × PbsForkState :=
  (p.2, { p.1.2.2 with used := p.1.2.2.used + 1 })

private def forkStepProj (x : StepInput) : List Bool × PbsForkState :=
  if x.2.1.1 then
    (x.2.2.table.find? (fun entry => entry.point == x.2.1.2)).elim
      ((x.1.answers[x.2.2.count]?).elim (forkSkipWith (x, [])) fun c => forkFreshFrom (x, c))
      fun entry => forkSkipWith (x, entry.challenge)
  else forkSignFrom (x, x.1.transcripts.getD x.2.2.used default)

private theorem pbsForkStep_eq_proj (x : StepInput) :
    pbsForkStep x.1 x.2.1 x.2.2 = forkStepProj x := by
  obtain ⟨banks, ⟨hash, word⟩, state⟩ := x
  cases hash
  · rfl
  · simp only [pbsForkStep, forkStepProj, ite_true]
    cases state.table.find? (fun entry => entry.point == word) with
    | some entry => rfl
    | none => cases banks.answers[state.count]? <;> rfl

private theorem computableInPolyTime_pbsForkStep_proj :
    ComputableInPolyTime
      (fun (banks, request, state) => pbsForkStep banks request state)
      encStepInput (encProd encBits encPbsForkState) := by
  rw [show (fun (banks, request, state) => pbsForkStep banks request state) = forkStepProj from
    funext pbsForkStep_eq_proj]
  have hsign : ComputableInPolyTime forkSignFrom
      (encProd encStepInput encPbsForkTranscript) (encProd encBits encPbsForkState) := by
    have hpoint : ComputableInPolyTime
        (fun p : StepInput × PbsForkTranscript => encPbsHashInput (p.2.cm, p.2.tag, p.1.2.1.2))
        (encProd encStepInput encPbsForkTranscript) encBits :=
      ComputableInPolyTime.encoding_comp (by fun_prop)
    unfold forkSignFrom
    fun_prop
  have hfresh : ComputableInPolyTime forkFreshFrom (encProd encStepInput encBits)
      (encProd encBits encPbsForkState) := by
    unfold forkFreshFrom; fun_prop
  have hskip : ComputableInPolyTime forkSkipWith (encProd encStepInput encBits)
      (encProd encBits encPbsForkState) := by
    unfold forkSkipWith; fun_prop
  have hid : ComputableInPolyTime (fun x : StepInput => x) encStepInput encStepInput := by
    fun_prop
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun x (entry : PbsForkEntry) => entry.point == x.2.1.2)
    (show ComputableInPolyTime (fun x : StepInput => x.2.2.table) encStepInput
      (encList encPbsForkEntry) by fun_prop)
    (by fun_prop)
  have hanswer := ComputableInPolyTime.getElem? (encA := encBits)
    (show ComputableInPolyTime (fun x : StepInput => x.1.answers) encStepInput
      (encList encBits) by fun_prop)
    (show ComputableInPolyTime (fun x : StepInput => x.2.2.count) encStepInput encUnary by fun_prop)
  have hmiss := ComputableInPolyTime.optionElimWithInput hanswer
    (hskip.comp (hid.prod (ComputableInPolyTime.const [])))
    (body := fun x c => forkFreshFrom (x, c)) hfresh
  have hhash := ComputableInPolyTime.optionElimWithInput hfind hmiss
    (body := fun x entry => forkSkipWith (x, entry.challenge)) (hskip.comp (by fun_prop))
  have hread := ComputableInPolyTime.listGetDWithInput
    (show ComputableInPolyTime (fun x : StepInput => x.1.transcripts) encStepInput
      (encList encPbsForkTranscript) by fun_prop)
    (show ComputableInPolyTime (fun x : StepInput => x.2.2.used) encStepInput encUnary by fun_prop)
    default
  exact ComputableInPolyTime.ite'
    (show ComputableInPolyTime (fun x : StepInput => x.2.1.1) encStepInput encBool by fun_prop)
    hhash (hsign.comp (hid.prod hread))

/-- The native forking step is computable in polynomial time. -/
theorem computableInPolyTime_pbsForkStep :
    ComputableInPolyTime
      (fun (banks, request, state) => pbsForkStep banks request state)
      (encProd encPbsForkBanks (encProd (encProd encBool encBits) encPbsForkState))
      (encProd encBits encPbsForkState) :=
  computableInPolyTime_pbsForkStep_proj

/-- Run the guarded saved-coin replay against `pbsForkStep` from the empty state. -/
@[expose] noncomputable def pbsForkRun {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (input : PbsForkPassInput) : ProbComp ((List Bool × List Bool) × PbsForkState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (fun request state => pure (pbsForkStep input.banks request state)))
    (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word)) c e keyC keyD
      (input.secParam, input.publicKey, input.tape))).run ⟨[], [], 0, 0⟩

private def PbsForkInvariant (banks : PbsForkBanks) (state : PbsForkState) : Prop :=
  ∀ entry ∈ state.table, entry.challenge.length ≤ (encPbsForkBanks banks).length

private theorem forkInvariant_pbsForkStep_sign (banks : PbsForkBanks) (word : List Bool)
    (state : PbsForkState) (h : PbsForkInvariant banks state) :
    PbsForkInvariant banks (pbsForkStep banks (false, word) state).2 ∧
      (pbsForkStep banks (false, word) state).1.length ≤
        2 * (encPbsForkBanks banks).length + 1 ∧
      (encPbsForkState (pbsForkStep banks (false, word) state).2).length ≤
        (encPbsForkState state).length +
          60 * ((encPbsForkBanks banks).length + word.length + 1) := by
  obtain ⟨transcripts, answers⟩ := banks
  obtain ⟨table, log, count, used⟩ := state
  have hbanks : (encList encPbsForkTranscript transcripts).length ≤
      (encPbsForkBanks ⟨transcripts, answers⟩).length := by
    enc_len [encPbsForkBanks_apply]
  simp only [pbsForkStep, Bool.false_eq_true, ite_false, List.getD_eq_getElem?_getD]
  cases hget : transcripts[used]? with
  | none =>
    simp only [Option.getD_none,
      show (default : PbsForkTranscript) = ⟨⟨[], []⟩, [], [], []⟩ from rfl]
    refine ⟨fun entry hentry => ?_, by simp, ?_⟩
    · rcases List.mem_cons.mp hentry with rfl | hentry
      · simp
      · exact h entry hentry
    · enc_len [encPbsForkState_apply, encPbsForkEntry_apply, encPbsCommitPairWord_apply]
  | some tr =>
    have hmem := length_le_encList_of_mem encPbsForkTranscript (List.mem_of_getElem? hget)
    simp only [Option.getD_some]
    obtain ⟨cm, tag, ch, sig⟩ := tr
    refine ⟨fun entry hentry => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hentry with rfl | hentry
      · enc_len [encPbsForkTranscript_apply] at hmem ⊢
      · exact h entry hentry
    · enc_len [encPbsForkTranscript_apply] at hmem ⊢
    · enc_len [encPbsForkState_apply, encPbsForkEntry_apply, encPbsForkTranscript_apply,
        encPbsCommitPairWord_apply] at hmem ⊢

private theorem forkInvariant_pbsForkStep (banks : PbsForkBanks) (request : Bool × List Bool)
    (state : PbsForkState) (h : PbsForkInvariant banks state) :
    PbsForkInvariant banks (pbsForkStep banks request state).2 ∧
      (pbsForkStep banks request state).1.length ≤
        2 * (encPbsForkBanks banks).length + 1 ∧
      (encPbsForkState (pbsForkStep banks request state).2).length ≤
        (encPbsForkState state).length +
          60 * ((encPbsForkBanks banks).length + request.2.length + 1) := by
  obtain ⟨hash, word⟩ := request
  cases hash with
  | false => exact forkInvariant_pbsForkStep_sign banks word state h
  | true =>
    obtain ⟨transcripts, answers⟩ := banks
    obtain ⟨table, log, count, used⟩ := state
    have hbanks : (encList encBits answers).length ≤
        (encPbsForkBanks ⟨transcripts, answers⟩).length := by
      enc_len [encPbsForkBanks_apply]
    simp only [pbsForkStep, ite_true]
    cases hfind : table.find? (fun entry => entry.point == word) with
    | some entry =>
      have hch := h _ (List.mem_of_find?_eq_some hfind)
      refine ⟨h, ?_, ?_⟩
      · dsimp only at hch ⊢; omega
      · enc_len [encPbsForkState_apply]
    | none =>
      cases hget : answers[count]? with
      | none => exact ⟨h, by simp, by enc_len [encPbsForkState_apply]⟩
      | some ch =>
        have hch := length_le_encList_of_mem encBits (List.mem_of_getElem? hget)
        simp only [encBits_apply] at hch
        have hcount : count < answers.length := (List.getElem?_eq_some_iff.mp hget).1
        have hlen := length_le_length_encList encBits answers
        refine ⟨?_, ?_, ?_⟩
        · intro entry hentry
          rcases List.mem_cons.mp hentry with rfl | hentry
          · dsimp only; omega
          · exact h entry hentry
        · dsimp only; omega
        · enc_len [encPbsForkState_apply, encPbsForkEntry_apply] at hch ⊢

/-- `pbsForkRun` is strict PPT in `PbsForkPassInput`. -/
theorem isPPTOn_pbsForkRun {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn encPbsForkPassInput (encProd (encProd encBits encBits) encPbsForkState)
      (pbsForkRun machine c e keyC keyD) := by
  have hprepStep : ComputableInPolyTime
      (fun x : PbsForkPassInput × (Bool × List Bool) × PbsForkState =>
        (x.1.banks, x.2.1, x.2.2))
      (encProd encPbsForkPassInput (encProd (encProd encBool encBits) encPbsForkState))
      (encProd encPbsForkBanks (encProd (encProd encBool encBits) encPbsForkState)) := by
    have p1 := ComputableInPolyTime.fst encPbsForkPassInput
      (encProd (encProd encBool encBits) encPbsForkState)
    have p2 := ComputableInPolyTime.snd encPbsForkPassInput
      (encProd (encProd encBool encBits) encPbsForkState)
    have pbanks : ComputableInPolyTime
        (fun x : PbsForkPassInput × (Bool × List Bool) × PbsForkState => x.1.banks)
        (encProd encPbsForkPassInput (encProd (encProd encBool encBits) encPbsForkState))
        encPbsForkBanks :=
      (by fun_prop : ComputableInPolyTime PbsForkPassInput.banks encPbsForkPassInput
        encPbsForkBanks).comp p1
    have preq := (ComputableInPolyTime.fst (encProd encBool encBits) encPbsForkState).comp p2
    have pst := (ComputableInPolyTime.snd (encProd encBool encBits) encPbsForkState).comp p2
    exact pbanks.prod (preq.prod pst)
  have hhandler : IsPPTOn
      (encProd encPbsForkPassInput (encProd (encProd encBool encBits) encPbsForkState))
      (encProd encBits encPbsForkState)
      (fun (caller, request, state) => pure (pbsForkStep caller.banks request state)) :=
    (computableInPolyTime_pbsForkStep.comp hprepStep).isPPTOn
  refine (isOraclePPTOn_savedWordReplay machine c e keyC keyD).run_interpret_preprocess
    (input := encPbsForkPassInput) (operationEncoding := encBool)
    (stateEncoding := encPbsForkState)
    (handler := fun caller request state => pure (pbsForkStep caller.banks request state))
    (prepare := fun caller : PbsForkPassInput =>
      (caller.secParam, caller.publicKey, caller.tape))
    (initial := fun _ => (⟨[], [], 0, 0⟩ : PbsForkState))
    (resources := fun caller word =>
      60 * ((encPbsForkPassInput caller).length + word.length + 1))
    (by fun_prop) hhandler (ComputableInPolyTime.const _)
    (fun caller state => PbsForkInvariant caller.banks state) (fun _ _ => by simp)
    (by fun_prop) ?_
  intro caller request state hstate result hresult
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
  subst hresult
  obtain ⟨hinv, hreply, hgrowth⟩ :=
    forkInvariant_pbsForkStep caller.banks request state hstate
  have hbanks : (encPbsForkBanks caller.banks).length ≤
      (encPbsForkPassInput caller).length := by
    enc_len [encPbsForkPassInput_apply]
  exact ⟨hinv, by omega, by omega⟩

/-! ### Final check and native pass -/

/-- Final check of one native Abe–Okamoto forking pass on the forger's output `(msg, rawSig)`. -/
@[expose] def pbsForkFinish (F : PrimeOrderGroupFamily) (d : F.Desc) (pkz : List Bool)
    (answers : List (List Bool)) (out : (List Bool × List Bool) × PbsForkState) :
    ℕ × List Bool × PbsSignatureWord :=
  let ((msg, rawSig), state) := out
  let (pk, z) := (Decoder.bits.pair Decoder.bits).decode pkz
  let sigW := decoderPbsSignatureWord.decode rawSig
  let cmW := F.pbsReconCommitWord d pk z sigW
  let point := encPbsHashInput (cmW, z, msg)
  let (challenge, tag, queries) :=
    (state.table.find? (fun entry => entry.point == point)).elim
      (answers.getD state.count [], state.count + 1, state.count + 1)
      fun entry => (entry.challenge, entry.tag, state.count)
  let won := F.pbsVerifyWord d sigW challenge && !state.log.contains msg
  (if won && 0 < tag && tag ≤ answers.length && tag ≤ queries then tag else 0,
    challenge, sigW)

private abbrev FinishInput (F : PrimeOrderGroupFamily) :=
  (F.Desc × List Bool × List (List Bool)) × ((List Bool × List Bool) × PbsForkState)

private abbrev encFinishInput (F : PrimeOrderGroupFamily) : FinishInput F ↪ List Bool :=
  encProd (encProd F.encDesc (encProd encBits (encList encBits)))
    (encProd (encProd encBits encBits) encPbsForkState)

private def forkFinishPoint (F : PrimeOrderGroupFamily) (x : FinishInput F) : List Bool :=
  let pk := ((Decoder.bits.pair Decoder.bits).decode x.1.2.1).1
  let z := ((Decoder.bits.pair Decoder.bits).decode x.1.2.1).2
  let sigW := decoderPbsSignatureWord.decode x.2.1.2
  encPbsHashInput (F.pbsReconCommitWord x.1.1 pk z sigW, z, x.2.1.1)

private def forkFinishLookup (F : PrimeOrderGroupFamily) (x : FinishInput F) :
    List Bool × ℕ × ℕ :=
  (x.2.2.table.find? (fun entry => entry.point == forkFinishPoint F x)).elim
    (x.1.2.2.getD x.2.2.count [], x.2.2.count + 1, x.2.2.count + 1)
    fun entry => (entry.challenge, entry.tag, x.2.2.count)

private def forkFinishFrom (F : PrimeOrderGroupFamily)
    (p : FinishInput F × (List Bool × ℕ × ℕ)) : ℕ × List Bool × PbsSignatureWord :=
  let (x, challenge, tag, queries) := p
  let sigW := decoderPbsSignatureWord.decode x.2.1.2
  let won := F.pbsVerifyWord x.1.1 sigW challenge && !x.2.2.log.contains x.2.1.1
  (if won && 0 < tag && tag ≤ x.1.2.2.length && tag ≤ queries then tag else 0,
    challenge, sigW)

private theorem computableInPolyTime_forkFinishPoint (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (forkFinishPoint F) (encFinishInput F) encBits := by
  have h1 := ComputableInPolyTime.fst (encProd F.encDesc (encProd encBits (encList encBits)))
    (encProd (encProd encBits encBits) encPbsForkState)
  have h2 := ComputableInPolyTime.snd (encProd F.encDesc (encProd encBits (encList encBits)))
    (encProd (encProd encBits encBits) encPbsForkState)
  have hd := (ComputableInPolyTime.fst F.encDesc (encProd encBits (encList encBits))).comp h1
  have hpkz := (ComputableInPolyTime.fst encBits (encList encBits)).comp
    ((ComputableInPolyTime.snd F.encDesc (encProd encBits (encList encBits))).comp h1)
  have hdec := (Decoder.bits.pair Decoder.bits).computableInPolyTime.comp hpkz
  have hpk := (ComputableInPolyTime.fst encBits encBits).comp hdec
  have hz := (ComputableInPolyTime.snd encBits encBits).comp hdec
  have hout := (ComputableInPolyTime.fst (encProd encBits encBits) encPbsForkState).comp h2
  have hmsg := (ComputableInPolyTime.fst encBits encBits).comp hout
  have hsigW := decoderPbsSignatureWord.computableInPolyTime.comp
    ((ComputableInPolyTime.snd encBits encBits).comp hout)
  have hcmW := F.computableInPolyTime_pbsReconCommitWord hd hpk hz hsigW
  exact ComputableInPolyTime.encoding_comp (output := encPbsHashInput) (hcmW.prod (hz.prod hmsg))

private theorem computableInPolyTime_pbsForkFinish_proj (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun ((d, pkz, answers), out) => pbsForkFinish F d pkz answers out)
      (encFinishInput F) (encProd encUnary (encProd encBits encPbsSignatureWord)) := by
  have heq : (fun ((d, pkz, answers), out) => pbsForkFinish F d pkz answers out) =
      fun x => forkFinishFrom F (x, forkFinishLookup F x) :=
    funext fun ⟨⟨_, _, _⟩, ⟨_, _⟩, _⟩ => rfl
  rw [heq]
  have hpt := computableInPolyTime_forkFinishPoint F
  have htable : ComputableInPolyTime (fun x : FinishInput F => x.2.2.table) (encFinishInput F)
      (encList encPbsForkEntry) := by fun_prop
  have htest : ComputableInPolyTime
      (fun p : FinishInput F × PbsForkEntry => p.2.point == forkFinishPoint F p.1)
      (encProd (encFinishInput F) encPbsForkEntry) encBool :=
    (show ComputableInPolyTime (fun p : FinishInput F × PbsForkEntry => p.2.point)
      _ encBits by fun_prop).beq (hpt.comp (ComputableInPolyTime.fst _ _))
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun x (entry : PbsForkEntry) => entry.point == forkFinishPoint F x) htable htest
  have hanswers : ComputableInPolyTime (fun x : FinishInput F => x.1.2.2)
      (encFinishInput F) (encList encBits) := by fun_prop
  have hcount : ComputableInPolyTime (fun x : FinishInput F => x.2.2.count)
      (encFinishInput F) encUnary := by fun_prop
  have hfresh := ComputableInPolyTime.listGetDWithInput hanswers hcount []
  have hmiss : ComputableInPolyTime
      (fun x : FinishInput F => (x.1.2.2.getD x.2.2.count [], x.2.2.count + 1, x.2.2.count + 1))
      (encFinishInput F) (encProd encBits (encProd encUnary encUnary)) := by fun_prop
  have hhit : ComputableInPolyTime
      (fun p : FinishInput F × PbsForkEntry => (p.2.challenge, p.2.tag, p.1.2.2.count))
      (encProd (encFinishInput F) encPbsForkEntry)
      (encProd encBits (encProd encUnary encUnary)) := by
    fun_prop
  have hlookup : ComputableInPolyTime (forkFinishLookup F) (encFinishInput F)
      (encProd encBits (encProd encUnary encUnary)) := by
    unfold forkFinishLookup
    exact ComputableInPolyTime.optionElimWithInput hfind hmiss
      (body := fun x entry => (entry.challenge, entry.tag, x.2.2.count)) hhit
  let encP := encProd (encFinishInput F) (encProd encBits (encProd encUnary encUnary))
  have px := ComputableInPolyTime.fst (encFinishInput F)
    (encProd encBits (encProd encUnary encUnary))
  have pinfo := ComputableInPolyTime.snd (encFinishInput F)
    (encProd encBits (encProd encUnary encUnary))
  have hsigP := decoderPbsSignatureWord.computableInPolyTime.comp
    (show ComputableInPolyTime (fun p : FinishInput F × (List Bool × ℕ × ℕ) => p.1.2.1.2)
      encP encBits by fun_prop)
  have hdP : ComputableInPolyTime (fun p : FinishInput F × (List Bool × ℕ × ℕ) => p.1.1.1)
      encP F.encDesc :=
    (ComputableInPolyTime.fst F.encDesc _).comp ((ComputableInPolyTime.fst _ _).comp px)
  have hchP := (ComputableInPolyTime.fst encBits (encProd encUnary encUnary)).comp pinfo
  have hver := F.computableInPolyTime_pbsVerifyWord hdP hsigP hchP
  have hfrom : ComputableInPolyTime (forkFinishFrom F) encP
      (encProd encUnary (encProd encBits encPbsSignatureWord)) := by
    unfold forkFinishFrom; fun_prop
  exact hfrom.comp ((ComputableInPolyTime.id').prod hlookup)

/-- `pbsForkFinish` is computable in polynomial time. -/
theorem computableInPolyTime_pbsForkFinish (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun ((d, pkz, answers), out) => pbsForkFinish F d pkz answers out)
      (encProd (encProd F.encDesc (encProd encBits (encList encBits)))
        (encProd (encProd encBits encBits) encPbsForkState))
      (encProd encUnary (encProd encBits encPbsSignatureWord)) :=
  computableInPolyTime_pbsForkFinish_proj F

/-- One native pass of the Abe–Okamoto forking reduction. -/
@[expose] noncomputable def pbsForkPass (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (d : F.Desc) (input : PbsForkPassInput) : ProbComp (ℕ × List Bool × PbsSignatureWord) :=
  pbsForkFinish F d input.publicKey input.banks.answers <$>
    pbsForkRun machine c e keyC keyD input

/-- `pbsForkPass` is uniform strict PPT. -/
theorem isPPTOn_pbsForkPass (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encProd F.encDesc encPbsForkPassInput)
      (encProd encUnary (encProd encBits encPbsSignatureWord))
      (fun (d, input) => pbsForkPass F machine c e keyC keyD d input) := by
  have hrun := (isPPTOn_pbsForkRun machine c e keyC keyD).preprocess
    (input := encProd F.encDesc encPbsForkPassInput)
    (prepare := fun x : F.Desc × PbsForkPassInput => x.2)
    (ComputableInPolyTime.snd F.encDesc encPbsForkPassInput)
  have hprep : ComputableInPolyTime
      (fun p : (F.Desc × PbsForkPassInput) × ((List Bool × List Bool) × PbsForkState) =>
        ((p.1.1, p.1.2.publicKey, p.1.2.banks.answers), p.2))
      (encProd (encProd F.encDesc encPbsForkPassInput)
        (encProd (encProd encBits encBits) encPbsForkState))
      (encFinishInput F) := by fun_prop
  exact (hrun.map_with ((computableInPolyTime_pbsForkFinish_proj F).comp hprep)).congr
    fun _ => rfl

/-! ### Agreement with the typed forking program -/

section Agreement

open OracleComp

private abbrev TypedState (F : PrimeOrderGroupFamily) (m : ℕ) (d : F.Desc) :=
  ForkingReduction.State (List Bool) (BitString m) (List Bool)
    ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord)

private def positionTag : Option ℕ → ℕ
  | none => 0
  | some i => i + 1

private def nativeEntry {m : ℕ} : List Bool × BitString m × Option ℕ → PbsForkEntry
  | (x, c, position) => ⟨x, List.ofFn c, positionTag position⟩

private def nativeState {m : ℕ} {F : PrimeOrderGroupFamily} {d : F.Desc}
    (st : TypedState F m d) (used : ℕ) : PbsForkState :=
  ⟨st.table.map nativeEntry, st.log, st.count, used⟩

private noncomputable def typedRawStep {m : ℕ} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (request : Bool × List Bool) :
    StateT (TypedState F m d) (OracleComp (fun _ : List Bool => BitString m)) (List Bool) :=
  interpret (ForkingReduction.handler (FiatShamir.signer (F.pbsHashPointEmbedding d)))
    (interpret (sumHandler
      (fun msg => (fun s : (F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord =>
          encPbsSignatureWord s.2) <$>
        OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (BitString m))
          (Sum.inl msg))
      (fun word => OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (BitString m))
          (Sum.inr word)))
      (wordQuery (encBitString m) request.1 request.2))

private theorem typedRawStep_false {m : ℕ} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (word : List Bool) :
    typedRawStep (m := m) F d (false, word) =
      (fun s : (F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord =>
          encPbsSignatureWord s.2) <$>
        ForkingReduction.handler (FiatShamir.signer (F.pbsHashPointEmbedding d))
          (Sum.inl word) := by
  simp only [typedRawStep, wordQuery, interp_norm]

private theorem typedRawStep_true {m : ℕ} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (word : List Bool) :
    typedRawStep (m := m) F d (true, word) =
      List.ofFn <$>
        ForkingReduction.handler (FiatShamir.signer (F.pbsHashPointEmbedding d))
          (Sum.inr word) := by
  simp only [typedRawStep, wordQuery, interp_norm]
  rfl

private theorem find?_nativeTable {m : ℕ} (table : List (List Bool × BitString m × Option ℕ))
    (word : List Bool) :
    (table.map nativeEntry).find? (fun entry => entry.point == word) =
      (@List.lookup _ _ instBEqOfDecidableEq word table).map
        fun (c, position) => nativeEntry (word, c, position) := by
  induction table with
  | nil => rfl
  | cons entry table ih =>
    obtain ⟨x, c, position⟩ := entry
    by_cases hx : x = word
    · subst hx; simp [nativeEntry]
    · have hx' : @BEq.beq _ instBEqOfDecidableEq word x = false := by simpa using Ne.symm hx
      simp [nativeEntry, List.lookup_cons, hx, hx', ih]

private theorem pbsForkStep_nativeState {m : ℕ} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (answers : List (BitString m)) (default : BitString m) (st : TypedState F m d) (used : ℕ)
    (hsamples : st.samples = trs.drop used) (hused : used < trs.length)
    (hcount : st.count < answers.length) (request : Bool × List Bool) :
    let run := runWithAnswers default ((typedRawStep F d request).run st)
      (answers.drop st.count)
    pbsForkStep ⟨trs.map (pbsTranscriptWords F d), answers.map List.ofFn⟩ request
        (nativeState st used) =
      (run.1.1, nativeState run.1.2 (used + 1)) ∧
      run.1.2.samples = trs.drop (used + 1) ∧
      run.1.2.count = st.count + run.2.length ∧ run.2.length ≤ 1 := by
  obtain ⟨tr, htr⟩ : ∃ tr, trs[used]? = some tr := ⟨trs[used], List.getElem?_eq_getElem hused⟩
  have hhead : st.samples.headD (FiatShamir.signer (F.pbsHashPointEmbedding d)).fallback = tr := by
    rw [hsamples, List.headD_eq_head?_getD, List.head?_drop, htr, Option.getD_some]
  have htail : st.samples.tail = trs.drop (used + 1) := by rw [hsamples, List.tail_drop]
  obtain ⟨answer, hanswer⟩ : ∃ answer, answers[st.count]? = some answer :=
    ⟨answers[st.count], List.getElem?_eq_getElem hcount⟩
  have hnext : (answers.drop st.count).headD default = answer := by
    rw [List.headD_eq_head?_getD, List.head?_drop, hanswer, Option.getD_some]
  obtain ⟨op, word⟩ := request
  obtain ⟨t, c, sigW⟩ := tr
  cases op with
  | false =>
    have hget : (trs.map (pbsTranscriptWords F d)).getD used Inhabited.default =
        pbsTranscriptWords F d (t, c, sigW) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, htr]; rfl
    simp only [typedRawStep_false, StateT.run_map, OracleComp.runWithAnswers_map]
    simp only [ForkingReduction.handler, StateT.run, runWithAnswers_pure, hhead]
    simp only [FiatShamir.signer, ForkingReduction.State.record]
    refine ⟨?_, htail, by simp, by simp⟩
    simp only [pbsForkStep, Bool.false_eq_true, ite_false, nativeState, hget,
      List.map_cons, nativeEntry, positionTag, pbsTranscriptWords, pbsHashPointEmbedding]
    rfl
  | true =>
    simp only [typedRawStep_true, StateT.run_map, OracleComp.runWithAnswers_map]
    have hfind := find?_nativeTable st.table word
    cases hlookup : @List.lookup _ _ instBEqOfDecidableEq word st.table with
    | some entry =>
      obtain ⟨c', position⟩ := entry
      have hrun : (ForkingReduction.handler (FiatShamir.signer (F.pbsHashPointEmbedding d))
          (Sum.inr word)).run st = pure (c', { st with samples := st.samples.tail }) := by
        simp only [ForkingReduction.handler, StateT.run, hlookup]
      rw [hrun, runWithAnswers_pure]
      refine ⟨?_, htail, by simp, by simp⟩
      rw [hlookup] at hfind
      simp only [pbsForkStep, ite_true, nativeState, hfind, Option.map_some, nativeEntry]
    | none =>
      have hrun : (ForkingReduction.handler (FiatShamir.signer (F.pbsHashPointEmbedding d))
          (Sum.inr word)).run st =
          (fun c => (c, ⟨(word, c, some st.count) :: st.table, st.log, st.count + 1,
            st.samples.tail⟩)) <$> OracleComp.query word := by
        simp only [ForkingReduction.handler, StateT.run, hlookup]
      rw [hrun, runWithAnswers_map_query, hnext]
      refine ⟨?_, htail, by simp, by simp⟩
      rw [hlookup] at hfind
      have hget : (answers.map List.ofFn)[st.count]? = some (List.ofFn answer) := by
        rw [List.getElem?_map, hanswer]; rfl
      simp only [pbsForkStep, ite_true, nativeState, hfind, Option.map_none, hget,
        List.map_cons, nativeEntry, positionTag]

private abbrev nativeHandler (banks : PbsForkBanks) (request : Bool × List Bool) :
    StateT PbsForkState ProbComp (List Bool) :=
  fun state => pure (pbsForkStep banks request state)

private theorem run_nativeHandler {m : ℕ} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (answers : List (BitString m)) (default : BitString m) {α : Type}
    {program : OracleComp RawWordSpec α} {k : ℕ} (hk : IsQueryBounded program k)
    (st : TypedState F m d) (used : ℕ) (hsamples : st.samples = trs.drop used)
    (hused : used + k ≤ trs.length) (hcount : st.count + k ≤ answers.length) :
    let run := runWithAnswers default ((interpret (typedRawStep F d) program).run st)
      (answers.drop st.count)
    ∃ used', ProbComp.eval ((interpret (nativeHandler ⟨trs.map (pbsTranscriptWords F d),
        answers.map List.ofFn⟩) program).run (nativeState st used)) =
        PMF.pure (run.1.1, nativeState run.1.2 used') ∧
      run.1.2.samples = trs.drop used' ∧ run.1.2.count = st.count + run.2.length ∧
      run.2.length ≤ k := by
  induction hk generalizing st used with
  | pure a n =>
    refine ⟨used, ?_, hsamples, by simp, by simp⟩
    simp [ProbComp.eval_pure]
  | liftBind q cont n hcont ih =>
    obtain ⟨hstep, hsamples₁, hcount₁, hlen₁⟩ := pbsForkStep_nativeState F d trs answers default
      st used hsamples (by omega) (by omega) q
    generalize hrun₁ : runWithAnswers default ((typedRawStep F d q).run st)
      (answers.drop st.count) = run₁ at hstep hsamples₁ hcount₁ hlen₁
    obtain ⟨⟨reply, st₁⟩, queries₁⟩ := run₁
    dsimp only at hstep hsamples₁ hcount₁ hlen₁
    obtain ⟨used', heval, hsamples', hcount', hlen'⟩ := ih reply st₁ (used + 1) hsamples₁
      (by omega) (by omega)
    refine ⟨used', ?_, ?_, ?_, ?_⟩
    · have hq : (nativeHandler ⟨trs.map (pbsTranscriptWords F d), answers.map List.ofFn⟩ q).run
          (nativeState st used) = pure (reply, nativeState st₁ (used + 1)) := by
        rw [← hstep]; rfl
      simp only [interp_norm, pmf_norm, hq]
      rw [heval]
      simp only [runWithAnswers_bind, hrun₁, List.drop_drop, hcount₁]
    · simpa only [interp_norm, runWithAnswers_bind, hrun₁, List.drop_drop, hcount₁,
        Nat.add_comm] using hsamples'
    · simp only [interp_norm, runWithAnswers_bind, hrun₁, List.drop_drop, List.length_append]
      rw [Nat.add_comm queries₁.length, ← hcount₁, hcount']; omega
    · simp only [interp_norm, runWithAnswers_bind, hrun₁, List.drop_drop, List.length_append]
      rw [Nat.add_comm queries₁.length, ← hcount₁]; omega

private abbrev rawReplay {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (input : ℕ × List Bool × List Bool) : OracleComp RawWordSpec (List Bool × List Bool) :=
  savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
    c e keyC keyD input

private theorem run_interpret_handler_forge {m k : ℕ} {Control : Type}
    (F : PrimeOrderGroupFamily)
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ) (d : F.Desc)
    (y : F.Carrier d × F.Carrier d) (coins : List Bool) (st : TypedState F m d) :
    (interpret (ForkingReduction.handler (FiatShamir.signer (F.pbsHashPointEmbedding d)))
      ((F.pbsDecodedForger d (savedCoinForger machine (encBitString m)
        c e keyC keyD n)).forge y coins)).run st =
      Prod.map (Prod.map id (fun rawSig =>
        let sigW := decoderPbsSignatureWord.decode rawSig
        ((y.2, reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW)), sigW))) id <$>
        (interpret (typedRawStep F d)
          (rawReplay machine c e keyC keyD (n, encPbsKeyPairWord (F.encode d y.1, F.encode d y.2),
            coins))).run st := by
  simp only [pbsDecodedForger, savedCoinForger, rawReplay]
  rw [savedWordReplay_eq_interpret, interpret_interpret, interpret_map, interpret_interpret,
    StateT.run_map]
  rfl

private theorem forkIndexCode_validIndex (q count j : ℕ) (won : Bool) :
    forkIndexCode (OracleComp.validIndex q count (if won = true then some j else none)) =
      if (won && decide (0 < j + 1) && decide (j + 1 ≤ q) && decide (j + 1 ≤ count)) = true
      then j + 1 else 0 := by
  cases won
  · simp [OracleComp.validIndex, forkIndexCode]
  · by_cases h : j < q ∧ j < count
    · simp [OracleComp.validIndex, forkIndexCode, h]
    · simp only [OracleComp.validIndex, ↓reduceIte, Option.bind_some, h, ↓reduceDIte,
        forkIndexCode, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      split_ifs with hcond
      · exact False.elim (h ⟨by omega, by omega⟩)
      · rfl

private theorem pbsForkFinish_nativeState {m : ℕ} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d × F.Carrier d) (answers : List (BitString m))
    (default : BitString m) (msg rawSig : List Bool) (st : TypedState F m d) (used : ℕ)
    (queries : List (List Bool)) (hcount : st.count = queries.length)
    (hlt : st.count < answers.length) :
    let sigW := decoderPbsSignatureWord.decode rawSig
    let t := (y.2, reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW))
    let fin := OracleComp.runWithAnswers default
      (ForkingReduction.finish (FiatShamir.check (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
        y) ((msg, t, sigW), st)) (answers.drop queries.length)
    pbsForkFinish F d (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2))
        (answers.map List.ofFn) ((msg, rawSig), nativeState st used) =
      (forkIndexCode (OracleComp.validIndex answers.length (queries ++ fin.2).length fin.1.1),
        List.ofFn fin.1.2.challenge, fin.1.2.response) := by
  have hcontains (log : List (List Bool)) :
      @List.contains _ instBEqOfDecidableEq log msg = log.contains msg :=
    Bool.eq_iff_iff.mpr (by simp)
  have hpkz : (Decoder.bits.pair Decoder.bits).decode
      (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) = (F.encode d y.1, F.encode d y.2) :=
    Decoder.decode_enc (Decoder.bits.pair Decoder.bits) (F.encode d y.1, F.encode d y.2)
  dsimp only
  simp only [pbsForkFinish, hpkz, nativeState, F.pbsReconCommitWord_encode]
  generalize decoderPbsSignatureWord.decode rawSig = sigW
  rw [show encPbsHashInput (F.toPbsCommitPairWord d (reconCommit (F.generator d) y.1 y.2
      (F.decodePbsSignature d sigW)), F.encode d y.2, msg) =
      F.pbsHashPointEmbedding d (msg, (y.2, reconCommit (F.generator d) y.1 y.2
        (F.decodePbsSignature d sigW))) from rfl]
  generalize ht : (y.2, reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW)) = t
  have hver (ch : BitString m) : (F.pbsWordSigma d hm).verify y t ch sigW =
      F.pbsVerifyWord d sigW (List.ofFn ch) := by
    have hce : F.challengeEmbedding d hm ch = (ofBits (List.ofFn ch) : ZMod (F.order d)) := rfl
    rw [Bool.eq_iff_iff, F.pbsVerifyWord_eq_true_iff]
    simp only [pbsWordSigma, ← ht, decide_eq_true_eq, true_and, hce]
  have hfind := find?_nativeTable st.table (F.pbsHashPointEmbedding d (msg, t))
  cases hlookup : @List.lookup _ _ instBEqOfDecidableEq
      (F.pbsHashPointEmbedding d (msg, t)) st.table with
  | some entry =>
    obtain ⟨ch, position⟩ := entry
    rw [hlookup] at hfind
    have hrun : ForkingReduction.finish (FiatShamir.check (F.pbsHashPointEmbedding d)
        (F.pbsWordSigma d hm) y) ((msg, t, sigW), st) =
        pure (ForkingReduction.verdict (FiatShamir.check (F.pbsHashPointEmbedding d)
          (F.pbsWordSigma d hm) y) ((msg, t, sigW), st) ch position) := by
      simp only [ForkingReduction.finish, FiatShamir.check, hlookup]
    simp only [hfind, Option.map_some, Option.elim_some, nativeEntry, hrun,
      OracleComp.runWithAnswers_pure, List.append_nil]
    simp only [ForkingReduction.verdict, FiatShamir.check, hver, hcontains]
    cases position with
    | none => simp [positionTag, forkIndexCode, OracleComp.validIndex]
    | some j =>
      simp only [positionTag, List.length_map, ← hcount, forkIndexCode_validIndex]
      congr 4
  | none =>
    rw [hlookup] at hfind
    obtain ⟨answer, hanswer⟩ : ∃ answer, answers[st.count]? = some answer :=
      ⟨answers[st.count], List.getElem?_eq_getElem hlt⟩
    have hnext : (answers.drop queries.length).headD default = answer := by
      rw [← hcount, List.headD_eq_head?_getD, List.head?_drop, hanswer, Option.getD_some]
    have hget : (answers.map List.ofFn).getD st.count [] = List.ofFn answer := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hanswer]; rfl
    have hrun : ForkingReduction.finish (FiatShamir.check (F.pbsHashPointEmbedding d)
        (F.pbsWordSigma d hm) y) ((msg, t, sigW), st) =
        (fun c => ForkingReduction.verdict (FiatShamir.check (F.pbsHashPointEmbedding d)
          (F.pbsWordSigma d hm) y) ((msg, t, sigW), st) c (some st.count)) <$>
          OracleComp.query (F.pbsHashPointEmbedding d (msg, t)) := by
      simp only [ForkingReduction.finish, FiatShamir.check, hlookup]
    simp only [hfind, Option.map_none, Option.elim_none, hrun, OracleComp.runWithAnswers_map_query,
      hnext, hget]
    simp only [ForkingReduction.verdict, FiatShamir.check, hver, hcontains, List.length_map,
      List.length_append, List.length_singleton, ← hcount, forkIndexCode_validIndex]

end Agreement

/-- One native pass of `pbsForkPass` agrees exactly with `forkRunWords` of
`OracleComp.forkingAlgorithm` on `FiatShamir.forkingProgram` for `pbsWordSigma` and
`pbsDecodedForger`. -/
theorem eval_pbsForkPass (F : PrimeOrderGroupFamily) {m k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d × F.Carrier d) (coins : List Bool)
    (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (htrs : savedCoinBudget c e keyC keyD n ≤ trs.length)
    (answers : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString m) (default : BitString m) :
    ProbComp.eval (pbsForkPass F machine c e keyC keyD d
        ⟨n, encPbsKeyPairWord (F.encode d y.1, F.encode d y.2), coins,
          ⟨trs.map (pbsTranscriptWords F d), (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default
        (savedCoinBudget c e keyC keyD n + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
          (F.pbsDecodedForger d (savedCoinForger machine (encBitString m)
            c e keyC keyD n))) (y, coins, trs) answers)) := by
  let pkz := encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)
  have hR := isQueryBounded_savedWordReplay machine
    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
    (fun _ _ => OracleComp.IsCostBounded.query _) c e keyC keyD n pkz coins
  let st₀ : TypedState F m d := ⟨[], [], 0, trs⟩
  obtain ⟨used, heval, -, hcount, hlen⟩ := run_nativeHandler F d trs (List.ofFn answers) default hR
    st₀ 0 (by simp [st₀]) (by simpa using htrs) (by simp [st₀])
  generalize hrun : OracleComp.runWithAnswers default
    ((OracleComp.interpret (typedRawStep F d)
      (rawReplay machine c e keyC keyD (n, pkz, coins))).run st₀)
    ((List.ofFn answers).drop st₀.count) = run at heval hcount hlen
  obtain ⟨⟨⟨msg, rawSig⟩, st⟩, queries⟩ := run
  dsimp only at heval hcount hlen
  have hnative : ProbComp.eval (pbsForkPass F machine c e keyC keyD d
      ⟨n, pkz, coins, ⟨trs.map (pbsTranscriptWords F d), (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (pbsForkFinish F d pkz ((List.ofFn answers).map List.ofFn)
        ((msg, rawSig), nativeState st used)) := by
    simp only [pbsForkPass, ProbComp.eval_map, pbsForkRun, interpret_sumHandler_savedWordReplay]
    rw [show (⟨[], [], 0, 0⟩ : PbsForkState) = nativeState st₀ 0 from rfl, heval, PMF.pure_map]
  rw [hnative]
  simp only [OracleComp.forkingAlgorithm, FiatShamir.forkingProgram, ForkingReduction.program,
    OracleComp.runWithAnswers_bind, run_interpret_handler_forge, OracleComp.runWithAnswers_map]
  simp only [st₀, List.drop_zero] at hrun
  rw [hrun]
  simp only [st₀, Nat.zero_add] at hcount
  have hfinish := pbsForkFinish_nativeState F d hm y (List.ofFn answers) default msg rawSig st
    used queries hcount (by rw [List.length_ofFn]; omega)
  rw [List.length_ofFn] at hfinish
  rw [hfinish]
  simp only [Prod.map, id, OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput,
    forkRunWords]

end Cslib.Crypto.PrimeOrderGroupFamily
