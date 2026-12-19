/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.ForkVerify
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Two-Pass Forking Extractor and PPT Ideal Sampler for Word-Level LSAG

This module assembles the pre-sampled simulation-bank samplers (`lsagSampleBank`,
`lsagIdealSignBankPMF`), fork-context builder (`lsagBuildForkContext`), strict-PPT two-pass
discrete-logarithm extractor (`lsagGenericDLAdversary`), standalone PPT ideal signing sampler
(`lsagSampleIdealSign`), and common public-input and verification length bounds on top of
`ForkMachine` and `ForkVerify`.

## Main definitions

* `Cslib.Crypto.LSAGSampledKeys`, `LSAGSampledBanks`: staged sampling records for
  `lsagGenericDLAdversary`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagGenericDLAdversary`: unified two-pass forking
  discrete-logarithm extractor targeting both EUF-CMA (`isLink = false`) and `t`-linkability
  (`isLink = true`).
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagSampleIdealSign`,
  `LSAGSampleIdealSignParams`, `LSAGSampleIdealSignIn`: strict-PPT ideal signing sampler and its
  framed encodings.

## Main results

* `isPPTOn_lsagGenericDLAdversary`: uniform strict-PPT certificate for `lsagGenericDLAdversary`.
* `isPPTOn_lsagSampleIdealSign`, `closeTo_lsagSampleIdealSign_ideal`,
  `length_lsagSampleIdealSign_table_le`, `length_lsagSampleIdealSign_sig_le`: strict-PPT
  realization, ideal closeness, and table/signature length bounds for `lsagSampleIdealSign`.
* `length_decoderWordLSAGSignReq_ring_le`, `exists_length_encWordLSAGPublicInput_both_le`:
  polynomial length bounds for decoded signing requests and public inputs.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM OracleComp
open scoped ENNReal NNReal Cslib.Probability.PMF DecodablePrimeOrderGroupFamily

/-! ### Staged sampling records for the two-pass extractor -/

/-- Pre-sampled key/index/coin-tape record drawn in the first stage of `lsagGenericDLAdversary`. -/
@[ext]
structure LSAGSampledKeys where
  /-- Guessed honest-key embedding position `iTarget`. -/
  iTarget : ℕ
  /-- Tag-base exponent `β`. -/
  beta : ℕ
  /-- Sampled honest key exponents. -/
  sks : List ℕ
  /-- Saved random coin tape for the adversary machine. -/
  tape : List Bool
  deriving DecidableEq

/-- Framed word encoding of `LSAGSampledKeys`. -/
private enc_structure encLSAGSampledKeys : LSAGSampledKeys where
  iTarget : encUnary, beta : encNat, sks : (encList encNat), tape : encBits

/-- Pre-sampled simulation banks, answer tapes, and fork-index guesses drawn in the second stage
of `lsagGenericDLAdversary`. -/
@[ext]
structure LSAGSampledBanks where
  /-- Pre-sampled `Sign` simulation banks. -/
  simBanks : List WordLSAGSignBank
  /-- First-pass external `Hash` answer tape. -/
  answers : List (List Bool)
  /-- Second-pass replacement external `Hash` answer tape. -/
  answers' : List (List Bool)
  /-- Guessed ring step `k*`. -/
  kStarGuess : ℕ
  /-- Guessed query index `pos((k* + 1) % L)`. -/
  qNextGuess : ℕ
  deriving DecidableEq

/-- Framed word encoding of `LSAGSampledBanks`. -/
private enc_structure encLSAGSampledBanks : LSAGSampledBanks where
  simBanks : (encList encWordLSAGSignBank), answers : (encList encBits),
  answers' : (encList encBits), kStarGuess : encUnary, qNextGuess : encUnary

namespace DecodablePrimeOrderGroupFamily

/-! ### Simulation bank samplers, context builder, and generic DL adversary -/

/-- Sample one `WordLSAGSignBank` with `ringMax` scalar words and `ringMax` `m`-bit words. -/
@[expose] noncomputable def lsagSampleBank {F : DecodablePrimeOrderGroupFamily}
    (n : ℕ) (d : F.Desc) (m ringMax : ℕ) : ProbComp WordLSAGSignBank := do
  let sWords ← OracleComp.replicate ringMax
    ((fun x => (x % F.order d).bits) <$> F.sampleExp n d)
  (fun cWords => (⟨sWords, cWords⟩ : WordLSAGSignBank)) <$>
    OracleComp.replicate ringMax (BitString.sampleList m)

/-- Ideal distribution matching `lsagSampleBank`, using uniform `ZMod (F.order d)` scalars. -/
@[expose] noncomputable def lsagIdealSignBankPMF (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m ringMax : ℕ) : PMF WordLSAGSignBank := do
  let sVec ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ringMax
  let cVec ← PMF.iid (PMF.uniformOfFintype (BitString m)) ringMax
  return ⟨List.ofFn fun i => (sVec i).val.bits, List.ofFn fun i => List.ofFn (cVec i)⟩

private theorem eval_replicate_sampleExp_words (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (k : ℕ) :
    ProbComp.eval (OracleComp.replicate k ((fun x => (x % F.order d).bits) <$> F.sampleExp n d)) =
      PMF.map (fun v : Fin k → ZMod (F.order d) => List.ofFn fun i => (v i).val.bits)
        (PMF.iid ((F.sampleExp n d).eval.map (Nat.cast : ℕ → ZMod (F.order d))) k) := by
  rw [ProbComp.eval_replicate_iid, ProbComp.eval_map, PMF.iid_map, PMF.iid_map,
    PMF.map_comp, PMF.map_comp]
  congr 1 with v
  simp [ZMod.val_natCast]

/-- `lsagSampleBank` is within `ringMax / 2 ^ n` statistical distance of `lsagIdealSignBankPMF`. -/
theorem closeTo_lsagSampleBank_ideal (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m ringMax : ℕ) :
    CloseTo (F.lsagSampleBank n d m ringMax).eval (F.lsagIdealSignBankPMF d m ringMax)
      (((ringMax : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) := by
  have hsiid := ((F.closeTo_uniform_sampleExp n d).symm.iid ringMax).bind_left
    fun sVec : Fin ringMax → ZMod (F.order d) =>
      (PMF.iid (PMF.uniformOfFintype (BitString m)) ringMax).bind fun cVec =>
        PMF.pure (⟨List.ofFn fun i => (sVec i).val.bits,
          List.ofFn fun i => List.ofFn (cVec i)⟩ : WordLSAGSignBank)
  rw [ENNReal.coe_mul, ENNReal.coe_natCast]
  simpa only [lsagSampleBank, lsagIdealSignBankPMF, ProbComp.eval_bind,
    eval_replicate_sampleExp_words, ProbComp.eval_map, ProbComp.eval_replicate_sampleList,
    pmf_norm, PMF.iid_uniformOfFintype, ← PMF.bind_pure_comp,
    List.map_ofFn, Function.comp_def] using hsiid

private theorem lsagIdealSignBank_unenc_eq_lsagSignIdeal (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m ringMax : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (table : List WordLSAGForkEntry)
    (hpos : 0 < ring.length) (hle : ring.length ≤ ringMax) :
    (F.lsagIdealSignBankPMF d m ringMax).map (fun bank =>
      let entries := F.lsagIdealEntries d hWord keyImage ring msg bank.sWords bank.cWords
      (⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take ring.length⟩,
        lsagInsertForkTable entries table |>.map fun e => (e.point, e.ans))) =
    F.lsagSignIdeal d m hWord keyImage ring msg (table.map fun e => (e.point, e.ans)) := by
  unfold lsagIdealSignBankPMF lsagSignIdeal lsagSignIdealWithCoins
  simp only [pmf_norm]
  rw [← Probability.PMF.iid_map_castLE (PMF.uniformOfFintype (ZMod (F.order d))) hle, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun sVec => ?_)
  dsimp only [Function.comp_def]
  rw [← Probability.PMF.iid_map_castLE (PMF.uniformOfFintype (BitString m)) hle, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun cVec => ?_)
  have hsTake : (List.ofFn fun i : Fin ringMax => (sVec i).val.bits).take ring.length =
      List.ofFn fun i : Fin ring.length => (sVec (Fin.castLE hle i)).val.bits :=
    List.ext_getElem (by simp [hle]) fun i hi1 _ => by simp
  have hc0 : (List.ofFn fun i : Fin ringMax => List.ofFn (cVec i)).getD 0 [] =
      (List.ofFn fun i : Fin ring.length => List.ofFn (cVec (Fin.castLE hle i))).getD 0 [] := by
    simp [List.getD_eq_getElem?_getD, hpos, hpos.trans_le hle]
  have hent : F.lsagIdealEntries d hWord keyImage ring msg
      (List.ofFn fun i : Fin ringMax => (sVec i).val.bits)
      (List.ofFn fun i : Fin ringMax => List.ofFn (cVec i)) =
      F.lsagIdealEntries d hWord keyImage ring msg
      (List.ofFn fun i : Fin ring.length => (sVec (Fin.castLE hle i)).val.bits)
      (List.ofFn fun i : Fin ring.length => List.ofFn (cVec (Fin.castLE hle i))) := by
    refine List.map_congr_left fun t ht => ?_
    have ht' : t < ring.length := List.mem_range.mp ht
    have hm : (t + 1) % ring.length < ring.length := Nat.mod_lt _ hpos
    simp [List.getD_eq_getElem?_getD, ht', hm, ht'.trans_le hle, hm.trans_le hle]
  have hsLen : (List.ofFn fun i : Fin ring.length =>
      (sVec (Fin.castLE hle i)).val.bits).take ring.length =
      List.ofFn fun i : Fin ring.length => (sVec (Fin.castLE hle i)).val.bits := by simp
  dsimp only [Function.comp_def]
  rw [lsagInsertForkTable_eraseTags, hsTake, hsLen, hc0, hent]

/-- Ideal bank sampling followed by encoded-signature and tag-erased fork-table insertion
reproduces `lsagSignIdeal`. -/
theorem lsagIdealSignBank_eq_lsagSignIdeal (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m ringMax : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (table : List WordLSAGForkEntry)
    (hpos : 0 < ring.length) (hle : ring.length ≤ ringMax) :
    (F.lsagIdealSignBankPMF d m ringMax).map (fun bank =>
      let entries := F.lsagIdealEntries d hWord keyImage ring msg bank.sWords bank.cWords
      (encWordLSAGSig ⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take ring.length⟩,
        lsagInsertForkTable entries table |>.map fun e => (e.point, e.ans))) =
    (F.lsagSignIdeal d m hWord keyImage ring msg (table.map fun e => (e.point, e.ans))).map
      (fun r => (encWordLSAGSig r.1, r.2)) := by
  have h := F.lsagIdealSignBank_unenc_eq_lsagSignIdeal d m ringMax hWord keyImage ring msg
    table hpos hle
  simpa only [PMF.map_comp, Function.comp_def] using
    congrArg (PMF.map fun r : WordLSAGSig × List (List Bool × List Bool) =>
      (encWordLSAGSig r.1, r.2)) h

private theorem isPPTOn_lsagSampleBank {F : DecodablePrimeOrderGroupFamily} :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary)))
      encWordLSAGSignBank (fun (n, d, m, ringMax) => F.lsagSampleBank n d m ringMax) := by
  realize_ppt [lsagSampleBank]

/-- Build a `WordLSAGForkContext` embedding the discrete-log challenge `uWord` at `iTarget`. -/
@[expose] def lsagBuildForkContext (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ) (uWord : List Bool)
    (beta iTarget maxVer kStarGuess qNextGuess : ℕ) (sks : List ℕ) :
    WordLSAGForkContext F :=
  let pkList₀ := sks.map fun s => F.smul (d, s, F.encode d (F.generator d))
  let pkList := if iTarget < sks.length then
      pkList₀.take iTarget ++ uWord :: pkList₀.drop (iTarget + 1)
    else pkList₀
  ⟨n, d, m, F.smul (d, beta, F.encode d (F.generator d)), pkList,
    beta, maxVer, kStarGuess, qNextGuess⟩

/-- Sample target index, tag-base exponent, honest key exponents, and adversary coin tape. -/
@[expose] noncomputable def lsagSampleKeys (F : DecodablePrimeOrderGroupFamily)
    (ringSize coinBudget : ℕ → ℕ) (n : ℕ) (d : F.Desc) : ProbComp LSAGSampledKeys := do
  let iTarget ← ProbComp.sampleDyadicIndex (ringSize n)
  let beta ← F.sampleExp n d
  let sks ← OracleComp.replicate (ringSize n) (F.sampleExp n d)
  (fun tape => (⟨iTarget, beta, sks, tape⟩ : LSAGSampledKeys)) <$>
    BitString.sampleList (coinBudget n)

/-- Sample simulation banks, two external `Hash` answer tapes, and fork-index guesses. -/
@[expose] noncomputable def lsagSampleBanks (F : DecodablePrimeOrderGroupFamily)
    (chalBits Q_adv ringMax maxVerify Q_fork : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) : ProbComp LSAGSampledBanks := do
  let simBanks ← OracleComp.replicate (Q_adv n)
    (F.lsagSampleBank n d (chalBits n) (ringMax n))
  let answers ← OracleComp.replicate (Q_fork n) (BitString.sampleList (chalBits n))
  let answers' ← OracleComp.replicate (Q_fork n) (BitString.sampleList (chalBits n))
  let kStarGuess ← ProbComp.sampleDyadicIndex (maxVerify n)
  (fun qNextGuess => (⟨simBanks, answers, answers', kStarGuess, qNextGuess⟩ : LSAGSampledBanks)) <$>
    ProbComp.sampleDyadicIndex (Q_fork n)

/-- Run two correlated native forking passes sharing `(ctx, tape, simBanks)` and splicing `answers'`
at `pass1.forkCode - 1`, returning the extracted discrete-log witness word. -/
@[expose] noncomputable def lsagTwoForkPasses (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c dm pubC pubD : ℕ)
    (ctx : WordLSAGForkContext F) (tape : List Bool)
    (simBanks : List WordLSAGSignBank) (answers answers' : List (List Bool)) :
    ProbComp (List Bool) := do
  let pass1 ← F.lsagGenericForkPass isLink machine c dm pubC pubD ⟨ctx, tape, ⟨simBanks, answers⟩⟩
  let answers2 := answers.take (pass1.forkCode - 1) ++ answers'.drop (pass1.forkCode - 1)
  (fun pass2 => F.lsagForkOutput ctx.desc pass1 pass2) <$>
    F.lsagGenericForkPass isLink machine c dm pubC pubD ⟨ctx, tape, ⟨simBanks, answers2⟩⟩

/-- Generic two-pass forking discrete-logarithm extractor targeting EUF-CMA (`isLink = false`) or
`t`-linkability (`isLink = true`) adversaries over explicit step and query budgets. -/
@[expose] noncomputable def lsagGenericDLAdversary (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) (ringSize chalBits Q_adv ringMax maxVerify Q_fork coinBudget : ℕ → ℕ)
    {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c dm pubC pubD : ℕ)
    (n : ℕ) (du : F.Desc × List Bool) : ProbComp (List Bool) := do
  let keys ← F.lsagSampleKeys ringSize coinBudget n du.1
  let banks ← F.lsagSampleBanks chalBits Q_adv ringMax maxVerify Q_fork n du.1
  F.lsagTwoForkPasses isLink machine c dm pubC pubD
    (F.lsagBuildForkContext n du.1 (chalBits n) du.2
      keys.beta keys.iTarget (maxVerify n) banks.kStarGuess banks.qNextGuess keys.sks)
    keys.tape banks.simBanks banks.answers banks.answers'

/-- `lsagGenericDLAdversary` is uniform strict PPT (`IsPPTOn`) on `F.encDiscreteLogInput`
whenever all ring, challenge, query, verification, and coin-budget schedules are polynomial-time
computable. -/
theorem isPPTOn_lsagGenericDLAdversary (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {ringSize chalBits Q_adv ringMax maxVerify Q_fork coinBudget : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hQadv : ComputableInPolyTime Q_adv encUnary encUnary)
    (hrmax : ComputableInPolyTime ringMax encUnary encUnary)
    (hmver : ComputableInPolyTime maxVerify encUnary encUnary)
    (hQfork : ComputableInPolyTime Q_fork encUnary encUnary)
    (hcoins : ComputableInPolyTime coinBudget encUnary encUnary)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c dm pubC pubD : ℕ) :
    IsPPTOn F.toPrimeOrderGroupFamily.encDiscreteLogInput encBits
      (fun x => F.lsagGenericDLAdversary isLink ringSize chalBits Q_adv ringMax maxVerify
        Q_fork coinBudget machine c dm pubC pubD x.1 x.2) := by
  have _ := F.isPPTOn_lsagSampleBank
  have _ := F.isPPTOn_lsagGenericForkPass isLink machine c dm pubC pubD
  have _ := @Cslib.Probability.isPPTOn_sampleDyadicIndex
  realize_ppt [lsagGenericDLAdversary, lsagSampleKeys, lsagSampleBanks, lsagTwoForkPasses,
    lsagBuildForkContext]

/-! ### Standalone strict-PPT ideal signing sampler (`lsagSampleIdealSign`) -/

/-- Sampled ideal LSAG signing using `lsagSampleBank` and `lsagSignIdealWithCoins` in `ProbComp`,
returning a simulated word signature and updated random-oracle table. -/
@[expose] noncomputable def lsagSampleIdealSign (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (table : List (List Bool × List Bool)) :
    ProbComp (WordLSAGSig × List (List Bool × List Bool)) := do
  let bank ← F.lsagSampleBank n d m ring.length
  return F.lsagSignIdealWithCoins d hWord keyImage ring msg bank.sWords bank.cWords table

/-- Ideal signing parameters `(secParam, desc, chalBits, tagBase, keyImage, ring, msg)`. -/
@[ext]
structure LSAGSampleIdealSignParams (F : DecodablePrimeOrderGroupFamily) where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Group family description. -/
  desc : F.Desc
  /-- Challenge bit-length. -/
  chalBits : ℕ
  /-- Linkability tag base word `h`. -/
  tagBase : List Bool
  /-- Key-image word `I`. -/
  keyImage : List Bool
  /-- Ring public-key list. -/
  ring : List (List Bool)
  /-- Message bit word. -/
  msg : List Bool

/-- Framed encoding of `LSAGSampleIdealSignParams`. -/
enc_structure encLSAGSampleIdealSignParams (F : DecodablePrimeOrderGroupFamily) :
    LSAGSampleIdealSignParams F where
  secParam : encUnary, desc : F.encDesc, chalBits : encUnary, tagBase : encBits,
  keyImage : encBits, ring : (encList encBits), msg : encBits

/-- Input `(params, table)` for `lsagSampleIdealSign`. -/
@[ext]
structure LSAGSampleIdealSignIn (F : DecodablePrimeOrderGroupFamily) where
  /-- Ideal signing parameters. -/
  params : LSAGSampleIdealSignParams F
  /-- Current random-oracle table. -/
  table : List (List Bool × List Bool)

/-- Framed encoding of `LSAGSampleIdealSignIn`. -/
enc_structure encLSAGSampleIdealSignIn (F : DecodablePrimeOrderGroupFamily) :
    LSAGSampleIdealSignIn F where
  params : (encLSAGSampleIdealSignParams F), table : encLSAGROTable

private theorem computableInPolyTime_lsagInsertFreshTable_comp {α : Type} {enc : α ↪ List Bool}
    {entries table : α → List (List Bool × List Bool)}
    (he : ComputableInPolyTime entries enc (encList (encProd encBits encBits)))
    (ht : ComputableInPolyTime table enc (encList (encProd encBits encBits))) :
    ComputableInPolyTime (fun x => lsagInsertFreshTable (entries x) (table x))
      enc (encList (encProd encBits encBits)) := by
  have hfork : ComputableInPolyTime
      (fun x => (lsagInsertForkTable (entries x)
        ((table x).map fun kv => (⟨kv.1, kv.2, 0⟩ : WordLSAGForkEntry))).map
          fun e => (e.point, e.ans))
      enc (encList (encProd encBits encBits)) := by
    realize_ppt
  refine hfork.of_enc_eq fun x => congrArg (encList (encProd encBits encBits)) ?_
  have h := lsagInsertForkTable_eraseTags (entries x)
    ((table x).map fun kv => (⟨kv.1, kv.2, 0⟩ : WordLSAGForkEntry))
  have hmap : (((table x).map fun kv : List Bool × List Bool =>
      (⟨kv.1, kv.2, 0⟩ : WordLSAGForkEntry)).map fun e => (e.point, e.ans)) = table x := by
    simp [List.map_map, Function.comp_def]
  rw [hmap] at h
  exact h.symm

/-- `lsagSampleIdealSign` is uniform strict PPT on encoded parameters and table. -/
theorem isPPTOn_lsagSampleIdealSign (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encLSAGSampleIdealSignIn F) (encProd encWordLSAGSig encLSAGROTable)
      (fun x => F.lsagSampleIdealSign x.params.secParam x.params.desc x.params.chalBits
        x.params.tagBase x.params.keyImage x.params.ring x.params.msg x.table) := by
  have _ := F.isPPTOn_lsagSampleBank
  have _ := @computableInPolyTime_lsagInsertFreshTable_comp
  realize_ppt [lsagSampleIdealSign, lsagSignIdealWithCoins]

/-- Statistical closeness of `lsagSampleIdealSign` to ideal signing `lsagSignIdeal`
(`ring.length / 2 ^ n`). -/
theorem closeTo_lsagSampleIdealSign_ideal (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (table : List (List Bool × List Bool)) :
    CloseTo
      (ProbComp.eval (F.lsagSampleIdealSign n d m hWord keyImage ring msg table))
      (F.lsagSignIdeal d m hWord keyImage ring msg table)
      (((ring.length : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  by_cases hpos : 0 < ring.length
  · let tblF : List WordLSAGForkEntry := table.map fun kv => ⟨kv.1, kv.2, 0⟩
    have htbl : (tblF.map fun e => (e.point, e.ans)) = table := by
      simp [tblF, List.map_map, Function.comp_def]
    let f : WordLSAGSignBank → WordLSAGSig × List (List Bool × List Bool) := fun bank =>
      let entries := F.lsagIdealEntries d hWord keyImage ring msg bank.sWords bank.cWords
      (⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take ring.length⟩,
        lsagInsertForkTable entries tblF |>.map fun e => (e.point, e.ans))
    have hbank : CloseTo ((ProbComp.eval (F.lsagSampleBank n d m ring.length)).map f)
        ((F.lsagIdealSignBankPMF d m ring.length).map f)
        ((((ring.length : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) :=
      ((F.closeTo_lsagSampleBank_ideal n d m ring.length).map f).mono
        (le_of_eq (congrArg ENNReal.ofNNReal (mul_one_div _ _)))
    have heq : (ProbComp.eval (F.lsagSampleBank n d m ring.length)).map f =
        ProbComp.eval (F.lsagSampleIdealSign n d m hWord keyImage ring msg table) := by
      simp only [lsagSampleIdealSign, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
        Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun bank => congrArg PMF.pure ?_)
      dsimp only [f, lsagSignIdealWithCoins]
      rw [lsagInsertForkTable_eraseTags _ tblF, htbl]
    rw [heq, F.lsagIdealSignBank_unenc_eq_lsagSignIdeal d m ring.length hWord keyImage ring
      msg tblF hpos le_rfl, htbl] at hbank
    exact hbank
  · have hnil : ring = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hpos)
    subst hnil
    simp [lsagSampleIdealSign, lsagSampleBank, OracleComp.replicate, lsagSignIdeal,
      lsagSignIdealWithCoins, lsagIdealEntries, List.ofFn_zero]

private theorem lsagInsertFreshTable_len_le (entries table : List (List Bool × List Bool)) :
    (encList (encProd encBits encBits) (lsagInsertFreshTable entries table)).length ≤
      (encList (encProd encBits encBits) table).length +
        (encList (encProd encBits encBits) entries).length := by
  induction entries generalizing table with
  | nil => simp [lsagInsertFreshTable]
  | cons kv rest ih =>
    simp only [lsagInsertFreshTable, encList_cons, length_delimit, List.length_append]
    refine (ih _).trans ?_
    split
    · omega
    · simp [encList_cons, length_delimit]; omega

private theorem lsagSampleIdealSign_nat_bound {ce de cb db w bl el : ℕ}
    (hw : 1 ≤ w) (hbl : bl ≤ cb * (12 * w) ^ db)
    (hel : el + 1 ≤ 10 * w + 10 * bl) :
    ce * (el + 1) ^ de ≤
      ce * (20 * (cb + 1) * 12 ^ db) ^ de * w ^ (de * max 1 db) := by
  have hW1 : w ≤ w ^ max 1 db :=
    le_self_pow₀ hw (Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
  have hWdb : w ^ db ≤ w ^ max 1 db := Nat.pow_le_pow_right hw (le_max_right 1 db)
  have h12pos : 1 ≤ 12 ^ db := Nat.one_le_pow _ _ (by omega)
  have hel' : el + 1 ≤ 20 * (cb + 1) * 12 ^ db * w ^ max 1 db := by
    rw [Nat.mul_pow] at hbl
    have hcb : 10 * (cb * (12 ^ db * w ^ db)) ≤ 10 * cb * 12 ^ db * w ^ max 1 db :=
      (by ring : 10 * (cb * (12 ^ db * w ^ db)) = 10 * cb * 12 ^ db * w ^ db) ▸
        Nat.mul_le_mul_left _ hWdb
    have hw10 : 10 * w ≤ 10 * 12 ^ db * w ^ max 1 db := by
      calc 10 * w ≤ 10 * (12 ^ db * w) := Nat.mul_le_mul_left 10 (Nat.le_mul_of_pos_left _ h12pos)
        _ ≤ 10 * (12 ^ db * w ^ max 1 db) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left _ hW1)
        _ = 10 * 12 ^ db * w ^ max 1 db := by ring
    calc el + 1 ≤ 10 * w + 10 * bl := hel
      _ ≤ 10 * w + 10 * (cb * (12 ^ db * w ^ db)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 10 hbl) _
      _ ≤ 10 * 12 ^ db * w ^ max 1 db + 10 * cb * 12 ^ db * w ^ max 1 db :=
          Nat.add_le_add hw10 hcb
      _ ≤ 20 * (cb + 1) * 12 ^ db * w ^ max 1 db := by
          rw [show 10 * 12 ^ db * w ^ max 1 db + 10 * cb * 12 ^ db * w ^ max 1 db =
              (10 + 10 * cb) * 12 ^ db * w ^ max 1 db by ring]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  calc ce * (el + 1) ^ de
      ≤ ce * (20 * (cb + 1) * 12 ^ db * w ^ max 1 db) ^ de :=
          Nat.mul_le_mul_left ce (Nat.pow_le_pow_left hel' de)
    _ = ce * (20 * (cb + 1) * 12 ^ db) ^ de * w ^ (de * max 1 db) := by
          rw [Nat.mul_pow, ← pow_mul]; ring

/-- Polynomial additive bound on the random-oracle table length growth across one call to
`lsagSampleIdealSign`, independent of `table`. -/
theorem length_lsagSampleIdealSign_table_le (F : DecodablePrimeOrderGroupFamily) :
    ∃ C D : ℕ, ∀ n d m hWord keyImage ring msg table sig tbl',
      (sig, tbl') ∈
        (ProbComp.eval (F.lsagSampleIdealSign n d m hWord keyImage ring msg table)).support →
        (encLSAGROTable tbl').length ≤
          (encLSAGROTable table).length +
            C * ((encLSAGSampleIdealSignParams F
              ⟨n, d, m, hWord, keyImage, ring, msg⟩).length + 1) ^ D := by
  obtain ⟨cb, db, hbankL⟩ := F.isPPTOn_lsagSampleBank.length_le
  have hentComp : ComputableInPolyTime
      (fun (p, bank) => F.lsagIdealEntries p.desc p.tagBase p.keyImage p.ring p.msg
        bank.sWords bank.cWords)
      (encProd (encLSAGSampleIdealSignParams F) encWordLSAGSignBank)
      (encList (encProd encBits encBits)) := by realize_ppt
  obtain ⟨ce, de, hentL⟩ := hentComp.polyBounded_length.exists_le
  refine ⟨ce * (20 * (cb + 1) * 12 ^ db) ^ de, de * max 1 db,
    fun n d m hWord keyImage ring msg table sig tbl' hmem => ?_⟩
  simp only [lsagSampleIdealSign, lsagSignIdealWithCoins, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hmem
  rcases hmem with ⟨bank, hbank, heq⟩
  obtain ⟨_, rfl⟩ := Prod.mk.inj heq
  let params : LSAGSampleIdealSignParams F := ⟨n, d, m, hWord, keyImage, ring, msg⟩
  have hbIn : (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary))
      (n, d, m, ring.length)).length + 1 ≤
      12 * ((encLSAGSampleIdealSignParams F params).length + 1) := by
    have hrl : ring.length ≤ (encList encBits ring).length := length_le_length_encList encBits ring
    dsimp only [params]
    enc_len [encUnary_apply, encLSAGSampleIdealSignParams_apply]
  have hbl : (encWordLSAGSignBank bank).length ≤
      cb * (12 * ((encLSAGSampleIdealSignParams F params).length + 1)) ^ db :=
    (hbankL (n, d, m, ring.length) bank hbank).trans
      (Nat.mul_le_mul_left cb (Nat.pow_le_pow_left hbIn db))
  have hel : (encProd (encLSAGSampleIdealSignParams F) encWordLSAGSignBank
      (params, bank)).length + 1 ≤
      10 * ((encLSAGSampleIdealSignParams F params).length + 1) +
        10 * (encWordLSAGSignBank bank).length := by
    enc_len
  have heLen : (encList (encProd encBits encBits)
      (F.lsagIdealEntries d hWord keyImage ring msg bank.sWords bank.cWords)).length ≤
      ce * (20 * (cb + 1) * 12 ^ db) ^ de *
        ((encLSAGSampleIdealSignParams F params).length + 1) ^ (de * max 1 db) :=
    (hentL (params, bank)).trans (lsagSampleIdealSign_nat_bound (by omega) hbl hel)
  exact (lsagInsertFreshTable_len_le _ table).trans (Nat.add_le_add_left heLen _)

/-- Polynomial bound on the signature encoding length produced by `lsagSampleIdealSign`,
independent of `table`. -/
theorem length_lsagSampleIdealSign_sig_le (F : DecodablePrimeOrderGroupFamily) :
    ∃ C D : ℕ, ∀ n d m hWord keyImage ring msg table sig tbl',
      (sig, tbl') ∈
        (ProbComp.eval (F.lsagSampleIdealSign n d m hWord keyImage ring msg table)).support →
        (encWordLSAGSig sig).length ≤
          C * ((encLSAGSampleIdealSignParams F
            ⟨n, d, m, hWord, keyImage, ring, msg⟩).length + 1) ^ D := by
  obtain ⟨cs, ds, hsOut⟩ := F.isPPTOn_lsagSampleIdealSign.length_le
  refine ⟨cs * 4 ^ ds, ds, fun n d m hWord keyImage ring msg table sig tbl' hmem => ?_⟩
  simp only [lsagSampleIdealSign, lsagSignIdealWithCoins, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hmem
  rcases hmem with ⟨bank, hbank, heq⟩
  obtain ⟨hsig, _⟩ := Prod.mk.inj heq
  let res0 := F.lsagSignIdealWithCoins d hWord keyImage ring msg bank.sWords bank.cWords []
  have hmem0 : res0 ∈ (ProbComp.eval
      (F.lsagSampleIdealSign n d m hWord keyImage ring msg [])).support := by
    simp only [lsagSampleIdealSign, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff]
    exact ⟨bank, hbank, rfl⟩
  have h1 := hsOut ⟨⟨n, d, m, hWord, keyImage, ring, msg⟩, []⟩ res0 hmem0
  have h2 : (encWordLSAGSig sig).length ≤
      (encProd encWordLSAGSig (encList (encProd encBits encBits)) res0).length := by
    rw [show sig = res0.1 by simpa only [res0, lsagSignIdealWithCoins] using hsig]; enc_len
  have h3 : (encLSAGSampleIdealSignIn F ⟨⟨n, d, m, hWord, keyImage, ring, msg⟩, []⟩).length + 1 ≤
      4 * ((encLSAGSampleIdealSignParams F
        ⟨n, d, m, hWord, keyImage, ring, msg⟩).length + 1) := by
    enc_len [encLSAGSampleIdealSignIn_apply, encList_nil]
  simpa only [mul_pow, ← mul_assoc] using
    h2.trans (h1.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left h3 ds)))

/-! ### Request, verification, argmax, and public-input length bounds -/

/-- Polynomial upper bound on the decoded signing-request ring length as a function of the query
word length. -/
theorem length_decoderWordLSAGSignReq_ring_le :
    ∃ dc dd : ℕ, ∀ w : List Bool,
      (decoderWordLSAGSignReq.decode w).ring.length ≤ dc * (w.length + 1) ^ dd := by
  have hcomp : ComputableInPolyTime decoderWordLSAGSignReq.decode encBits encWordLSAGSignReq := by
    realize_ppt
  obtain ⟨dc, dd, hle⟩ := (ComputableInPolyTime.isPPTOn hcomp).length_le
  refine ⟨dc, dd, fun w => ?_⟩
  have h1 := length_le_length_encList encBits (decoderWordLSAGSignReq.decode w).ring
  have h2 : (encList encBits (decoderWordLSAGSignReq.decode w).ring).length ≤
      (encWordLSAGSignReq (decoderWordLSAGSignReq.decode w)).length := by
    rw [encWordLSAGSignReq_apply]
    exact length_le_encProd_left (encList encBits) (encProd encBits encUnary)
      ((decoderWordLSAGSignReq.decode w).ring,
        (decoderWordLSAGSignReq.decode w).msg, (decoderWordLSAGSignReq.decode w).signerIdx)
  exact h1.trans (h2.trans (by simpa only [encBits_apply] using hle w _ (by simp)))

/-- Total verification ring length of a singleton forgery list is bounded by its encoding length. -/
theorem lsagTotalVerifyLen_le_encForge (fg : WordLSAGForge) :
    lsagTotalVerifyLen [fg] ≤ (encWordLSAGForge fg).length := by
  have h1 : lsagTotalVerifyLen [fg] = fg.ring.length := by simp [lsagTotalVerifyLen]
  have h2 := length_le_length_encList encBits fg.ring
  have h3 : (encList encBits fg.ring).length ≤ (encWordLSAGForge fg).length := by
    rw [encWordLSAGForge_apply]
    exact length_le_encProd_left (encList encBits) (encProd encBits encWordLSAGSig)
      (fg.ring, fg.msg, fg.sig)
  exact h1 ▸ h2.trans h3

/-- Total verification ring length of a linkability output is bounded by its encoding length. -/
theorem lsagTotalVerifyLen_le_encLinkOut (out : WordLSAGLinkOut) :
    lsagTotalVerifyLen out.sigs ≤ (encWordLSAGLinkOut out).length := by
  have h1 : lsagTotalVerifyLen out.sigs ≤ (encList encWordLSAGForge out.sigs).length := by
    rw [lsagTotalVerifyLen_eq_sum]
    refine (List.sum_le_sum fun fg _ => ?_).trans
      (sum_length_le_length_encList encWordLSAGForge out.sigs)
    simpa [lsagTotalVerifyLen] using lsagTotalVerifyLen_le_encForge fg
  have h2 : (encList encWordLSAGForge out.sigs).length ≤ (encWordLSAGLinkOut out).length := by
    rw [encWordLSAGLinkOut_apply]
    exact length_le_encProd_right (encList (encProd encBits encBits)) (encList encWordLSAGForge)
      (out.corruptKeys, out.sigs)
  exact h1.trans h2

/-- `lsagArgmaxTag tags` is strictly less than `tags.length` whenever `tags` is nonempty. -/
theorem lsagArgmaxTag_lt {tags : List ℕ} (ht : 0 < tags.length) :
    lsagArgmaxTag tags < tags.length := by
  have hfold : ∀ (xs : List ℕ) (best : ℕ × ℕ),
      (∀ x ∈ xs, x < tags.length) → best.1 < tags.length →
      (xs.foldl (fun (best : ℕ × ℕ) (t : ℕ) =>
        let v := tags.getD t 0
        if best.2 < v then (t, v) else best) best).1 < tags.length := by
    intro xs
    induction xs with
    | nil => intro best _ hbest; exact hbest
    | cons x rest ih =>
      intro best hxs hbest
      refine ih _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) ?_
      dsimp only
      split_ifs
      · exact hxs x (List.mem_cons_self ..)
      · exact hbest
  exact hfold (List.range tags.length) (0, 0) (fun x hx => List.mem_range.mp hx) ht

/-- Any real-setup public input `(n, d, hWord, kp.map Prod.fst)` obeys any length bound `pubBound`
that holds uniformly over ideal group-element public inputs. -/
theorem encWordLSAGPublicInput_real_length_le_of_ideal
    (F : DecodablePrimeOrderGroupFamily) {n ringLen pubBound : ℕ} {d : F.Desc}
    (hlenIdeal : ∀ (beta : ZMod (F.order d)) (sks : Fin ringLen → ZMod (F.order d)),
      (encProd encUnary (encWordLSAGPublicInput F)
        (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤ pubBound)
    {hWord : List Bool} (hh : hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support)
    {kp : List (List Bool × List Bool)}
    (hkp : kp ∈ (ProbComp.eval (F.lsagKeysGen ringLen n d)).support) :
    (encProd encUnary (encWordLSAGPublicInput F)
      (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubBound := by
  rw [lsagTagBaseGen, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hh
  obtain ⟨βRaw, _, hβeq⟩ := hh
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hβeq
  subst hβeq
  rw [F.smul_encode]
  have hmem := (ProbComp.mem_support_replicate_iff ringLen (F.schnorrSigKeyGen n d) kp).mp hkp
  have hlen := hmem.1
  have hex : ∀ i : Fin ringLen, ∃ α : ZMod (F.order d),
      (kp[i.val]'(by omega)).1 = F.encode d (α • F.generator d) := fun i => by
    have hi := hmem.2 (kp[i.val]'(by omega)) (List.getElem_mem (by omega))
    rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hi
    obtain ⟨α, _, hα⟩ := hi
    exact ⟨α, congrArg Prod.fst hα.symm⟩
  choose sks hsks using hex
  have hpkList : kp.map Prod.fst =
      List.ofFn fun i : Fin ringLen => F.encode d (sks i • F.generator d) :=
    List.ext_getElem (by simp [hlen]) fun i hi _ => by
      have hi' : i < ringLen := by simpa [hlen] using hi
      simpa [List.getElem_map, List.getElem_ofFn] using hsks ⟨i, hi'⟩
  rw [hpkList]
  exact hlenIdeal (βRaw : ZMod (F.order d)) sks

private theorem exists_length_encWordLSAGPublicInput_ideal_le
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {ringSize : ℕ → ℕ} (hring : ComputableInPolyTime ringSize encUnary encUnary) :
    ∃ pubC pubD : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
        (encProd encUnary (encWordLSAGPublicInput F)
          (n, ⟨d, F.encode d (beta • F.generator d),
            List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
          pubC * (n + 1) ^ pubD := by
  obtain ⟨dc, dk, hdescB⟩ := hdesc
  obtain ⟨rc, rk, hringB⟩ := hring.polyBounded_length.exists_le
  obtain ⟨ec, ek, hencB⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  have hpoly : PolynomiallyBounded (fun n =>
      let dl := dc * (n + 1) ^ dk
      let rl := rc * (n + 1) ^ rk
      let el := ec * (dl + 1) ^ ek
      let kl := rl * (2 * el + 3)
      2 * n + 2 * dl + 2 * el + 2 * kl + 12) := by dsimp only; fun_prop
  obtain ⟨pubC, pubD, hpubB⟩ := polynomiallyBounded_iff_le.mp hpoly
  refine ⟨pubC, pubD, fun n d hd beta sks => ?_⟩
  have hdn : (F.encDesc d).length ≤ dc * (n + 1) ^ dk := hdescB n d hd
  have hrn : ringSize n ≤ rc * (n + 1) ^ rk := by simpa using hringB n
  have hel : ∀ x : F.Carrier d, (F.encode d x).length ≤ ec * (dc * (n + 1) ^ dk + 1) ^ ek :=
    fun x => (hencB d x).trans (Nat.mul_le_mul_left ec (Nat.pow_le_pow_left (by omega) ek))
  have hpkL : (encList encBits (List.ofFn fun i : Fin (ringSize n) =>
      F.encode d (sks i • F.generator d))).length ≤
      rc * (n + 1) ^ rk * (2 * (ec * (dc * (n + 1) ^ dk + 1) ^ ek) + 3) := by
    rw [length_encList]
    have hsum : (List.map (fun a => 2 * (encBits a).length + 1)
        (List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d))).sum ≤
        (List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)).length *
          (2 * (ec * (dc * (n + 1) ^ dk + 1) ^ ek) + 3) := by
      refine (List.sum_le_length_nsmul _ (2 * (ec * (dc * (n + 1) ^ dk + 1) ^ ek) + 3)
        fun w hw => ?_).trans_eq (by rw [List.length_map, smul_eq_mul])
      rcases List.mem_map.mp hw with ⟨pk, hpk, rfl⟩
      rcases List.mem_ofFn.mp hpk with ⟨i, rfl⟩
      have hi := hel (sks i • F.generator d)
      simp only [encBits_apply]; omega
    rw [List.length_ofFn] at hsum
    exact hsum.trans (Nat.mul_le_mul_right _ hrn)
  have hh := hel (beta • F.generator d)
  have htot : (encProd encUnary (encWordLSAGPublicInput F)
      (n, ⟨d, F.encode d (beta • F.generator d),
        List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
      2 * n + 2 * (dc * (n + 1) ^ dk) + 2 * (ec * (dc * (n + 1) ^ dk + 1) ^ ek) +
      2 * (rc * (n + 1) ^ rk * (2 * (ec * (dc * (n + 1) ^ dk + 1) ^ ek) + 3)) + 12 := by
    rw [length_encProd, encWordLSAGPublicInput_apply]; enc_len
  exact htot.trans (hpubB n)

/-- Common polynomial bit-length bound on `n` and `WordLSAGPublicInput F` pairs across both the
real setup (`lsagTagBaseGen`, `lsagKeysGen`) and the ideal discrete-log simulator input. -/
theorem exists_length_encWordLSAGPublicInput_both_le
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {ringSize : ℕ → ℕ} (hring : ComputableInPolyTime ringSize encUnary encUnary) :
    ∃ pubC pubD : ℕ,
      (∀ n, ∀ d ∈ (setup n).support,
        ∀ hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support,
        ∀ kp ∈ (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).support,
          (encProd encUnary (encWordLSAGPublicInput F)
            (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubC * (n + 1) ^ pubD) ∧
      (∀ n, ∀ d ∈ (setup n).support,
        ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
          (encProd encUnary (encWordLSAGPublicInput F)
            (n, ⟨d, F.encode d (beta • F.generator d),
              List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
            pubC * (n + 1) ^ pubD) := by
  obtain ⟨pubC, pubD, hIdeal⟩ := F.exists_length_encWordLSAGPublicInput_ideal_le setup hdesc hring
  exact ⟨pubC, pubD, fun n d hd _ hh _ hkp =>
    F.encWordLSAGPublicInput_real_length_le_of_ideal (hIdeal n d hd) hh hkp, hIdeal⟩

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
