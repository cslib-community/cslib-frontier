/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.DHPSI.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat.ModIndex
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Shared chronological 1-of-`Q` DDH hybrid engine for `DH-PSI`

Implements the chronological query-index DDH hybrid reduction shared by 2-message client security,
2-message server security, and 3-message server security in word-level `DH-PSI`.

An adaptive environment queries the random oracle before revealing the keep/randomize partition
`(keepQueries, randQueries)`. The engine orders all distinct random-oracle queries chronologically
and transitions the randomized-set outputs one query rank at a time via a single DDH distinguisher
`dhpsiSpecToDDH` that embeds the challenge `v = b • g` at a uniformly sampled rank `idx < Q(n)`
and checks whether `idx` lands in `keepQueries`.

## Main definitions

* `Cslib.Crypto.Protocols.DHPSI.DHPSIBuildInput`, `Cslib.Crypto.Protocols.DHPSI.DHPSIHybridSpec`:
  parameterized view-builder input and hybrid specification record.
* `Cslib.Crypto.Protocols.DHPSI.dhpsiSpecStage1`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiHybridRandWord`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiHybridGame`: stage-1 program and rank-`limit` hybrid game.

## Main results

* `Cslib.Crypto.Protocols.DHPSI.dhpsiHybridGame_top_eq`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiHybridGame_bot_eq`: endpoint characterizations at rank `L`
  (real blinding) and rank `0` (independent uniform group elements).
* `Cslib.Crypto.Protocols.DHPSI.negligible_advantage_dhpsiHybrid_of_DDH`: DDH implies negligible
  distinguishing advantage between the top and bottom hybrid games, together with polynomial bounds
  on the Stage-2 cache size and `|randQueries|`.
-/

public section

namespace Cslib.Crypto.Protocols.DHPSI

open Cslib.Probability Cslib.RandomOracle Turing.MultiTapeTM OracleComp
open scoped NNReal ENNReal Cslib.Probability.PMF

/-! ### Public hybrid specification and game definitions -/

/-- Framed bit-string encoding of keep-entry quadruples `(q, H(q), H(q)^a, H(q)^{localExp * a})`. -/
abbrev encDHPSIKeepEntries :
    List (List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encList (encProd encBits (encProd encBits (encProd encBits encBits)))

/-- Input supplied to a protocol-specific guess-input builder inside the shared hybrid game. -/
@[ext] structure DHPSIBuildInput (Desc : Type) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Group description `d`. -/
  groupParameters : Desc
  /-- Adaptively chosen client/server sets and environment state. -/
  choice : DHPSIChoice
  /-- Corrupted party's sampled secret exponent. -/
  localExp : ℕ
  /-- Precomputed keep-set query/hash/blinded/double-blinded quadruples. -/
  keepEntries : List (List Bool × List Bool × List Bool × List Bool)
  /-- Hybrid blinded or uniform peer words for `randQueries`. -/
  randWords : List (List Bool)
  deriving DecidableEq

/-- Framed bit-string encoding of `DHPSIBuildInput`. -/
enc_structure encDHPSIBuildInput (Desc : Type) (encDesc : Desc ↪ List Bool) :
    DHPSIBuildInput Desc where
  secParam : encUnary, groupParameters : encDesc, choice : encDHPSIChoice, localExp : encNat,
  keepEntries : encDHPSIKeepEntries, randWords : (encList encBits)

/-- Parameterization of the shared chronological DDH hybrid game for a corrupted-party view `V`. -/
structure DHPSIHybridSpec (F : DecodablePrimeOrderGroupFamily) (V : Type) where
  /-- Framed bit-string encoding of the corrupted party's view. -/
  encV : V ↪ List Bool
  /-- Adaptive ROM environment. -/
  env : DHPSIEnvironment F.Desc V
  /-- Polynomial-time certificate for `env`. -/
  henv : env.IsPPT F.encDesc encV
  /-- Canonicalized words whose exact hashes and blinded images are kept throughout the hybrid. -/
  keepQueries : DHPSIChoice → List (List Bool)
  /-- Polynomial-time certificate for `keepQueries`. -/
  hkeep_poly : ComputableInPolyTime keepQueries encDHPSIChoice (encList encBits)
  /-- Length bound on `keepQueries`. -/
  hkeep_len : ∀ c, (keepQueries c).length ≤ (encDHPSIChoice c).length
  /-- Idempotence of canonicalization on `keepQueries`. -/
  hkeep_canon : ∀ c, dhpsiCanonWords (keepQueries c) = keepQueries c
  /-- Canonicalized words whose blinded images transition to uniform random group elements. -/
  randQueries : DHPSIChoice → List (List Bool)
  /-- Polynomial-time certificate for `randQueries`. -/
  hrand_poly : ComputableInPolyTime randQueries encDHPSIChoice (encList encBits)
  /-- Length bound on `randQueries`. -/
  hrand_len : ∀ c, (randQueries c).length ≤ (encDHPSIChoice c).length
  /-- Idempotence of canonicalization on `randQueries`. -/
  hrand_canon : ∀ c, dhpsiCanonWords (randQueries c) = randQueries c
  /-- Duplicate-freeness of `randQueries`. -/
  hrand_nodup : ∀ c, (randQueries c).Nodup
  /-- Disjointness between `keepQueries` and `randQueries`. -/
  hdisjoint : ∀ c x, x ∈ keepQueries c → x ∉ randQueries c
  /-- Protocol-specific deterministic map assembling `DHPSIGuessInput` from the hybrid outputs. -/
  buildGuessInput : DHPSIBuildInput F.Desc → DHPSIGuessInput F.Desc V
  /-- Polynomial-time certificate for `buildGuessInput`. -/
  hbuild_poly : ComputableInPolyTime buildGuessInput
    (encDHPSIBuildInput F.Desc F.encDesc) (encDHPSIGuessInput F.encDesc encV)

/-- Stage 1 of the hybrid: run `env.choose` and query all `keepQueries` on the random oracle. -/
@[expose] noncomputable def dhpsiSpecStage1 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) :
    FunctionOracleComp Unit (DHPSIChoice × List (List Bool × List Bool)) := do
  let choice ← spec.env.choose n d
  let hKeep ← dhpsiQueryHashes (dhpsiHashLen F d) (spec.keepQueries choice)
  return (choice, hKeep)

/-- Unfolding `dhpsiSpecStage1` under `ProbOracleComp.runWith (dhpsiROOracle F d)`. -/
theorem runWith_dhpsiSpecStage1 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc)
    (s : List ((Unit × List Bool) × List Bool)) {γ : Type}
    (k : (DHPSIChoice × List (List Bool × List Bool)) ×
      List ((Unit × List Bool) × List Bool) → PMF γ) :
    (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiSpecStage1 F spec n d) s).bind k =
      (ProbOracleComp.runWith (dhpsiROOracle F d) (spec.env.choose n d) s).bind fun p =>
        (ProbOracleComp.runWith (dhpsiROOracle F d)
          (dhpsiQueryHashes (dhpsiHashLen F d) (spec.keepQueries p.1)) p.2).bind fun q =>
          k ((p.1, q.1), q.2) := by
  simp only [dhpsiSpecStage1, runWith_norm, pmf_norm]

/-- Chronological query rank of `q` in a prepended RO cache (earliest distinct query has rank 0). -/
@[expose] def dhpsiQueryRank (st : List ((Unit × List Bool) × List Bool)) (q : List Bool) : ℕ :=
  st.reverse.findIdx fun ((_, key), _) => key == q

/-- Hybrid word sampler at chronological threshold `limit`: blinds cached queries of rank `< limit`
by `a`, and samples an independent uniform encoded group element otherwise. -/
@[expose] noncomputable def dhpsiHybridRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (a : ZMod (F.order d))
    (st : List ((Unit × List Bool) × List Bool)) (limit : ℕ) (y : List Bool) :
    PMF (List Bool) :=
  if dhpsiQueryRank st y < limit then
    PMF.pure (dhpsiBlindWord F d a.val ((st.lookup ((), y)).getD []))
  else
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun s => F.encode d (s • F.generator d)

/-- Shared Stage-2+3 execution parameterized by an oracle handler, randomized-word sampler, and
precomputed keep entries. -/
@[expose] noncomputable def dhpsiSpecStage23 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (randWord : State → List Bool → PMF (List Bool))
    (keepEntries : List (List Bool × List Bool × List Bool × List Bool))
    (n : ℕ) (d : F.Desc) (choice : DHPSIChoice) (localExp : ℕ) (st₁ : State) : Game := do
  let (_, st₂) ← ProbOracleComp.runWith oracle
    (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁
  let randWords ← (spec.randQueries choice).mapM (randWord st₂)
  let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
  (ProbOracleComp.runWith oracle (spec.env.guess gIn) st₂).map Prod.fst

/-- Keep-entry quadruples computed directly from Stage-1 hashes and exponent `a`. -/
@[expose] noncomputable def dhpsiHybridKeepEntries (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (a : ZMod (F.order d)) (localExp : ℕ) (hKeep : List (List Bool × List Bool)) :
    List (List Bool × List Bool × List Bool × List Bool) :=
  hKeep.map fun p =>
    (p.1, p.2, dhpsiBlindWord F d a.val p.2, dhpsiBlindWord F d (localExp * a.val) p.2)

/-- Chronological hybrid game at query-rank threshold `limit`. -/
@[expose] noncomputable def dhpsiHybridGame (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (limit : ℕ) (n : ℕ) (d : F.Desc) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let ((choice, hKeep), st₁) ←
    ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiSpecStage1 F spec n d) []
  let localExp ← ProbComp.eval (F.sampleNonzeroExp n d)
  dhpsiSpecStage23 F spec (dhpsiROOracle F d) (fun st₂ => dhpsiHybridRandWord F d a st₂ limit)
    (dhpsiHybridKeepEntries F d a localExp hKeep) n d choice localExp st₁

/-- Stage-2 cache length bound predicate for `dhpsiHybridGame_top_eq`. -/
@[expose] def DHPSIStage2CacheBounded (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) (L : ℕ) : Prop :=
  ∀ choice hKeep st₁,
    ((choice, hKeep), st₁) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiSpecStage1 F spec n d) []).support →
    ∀ ps st₂, (ps, st₂) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).support →
      st₂.length ≤ L

/-! ### PPT stateful chronological RO handler and local `simp`/`grind` layer -/

private noncomputable abbrev dhpsiUniformElem (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    PMF (List Bool) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).map fun s => F.encode d (s • F.generator d)

@[ext] private structure DHPSIROEntry where
  isBefore : Bool
  isAt : Bool
  query : List Bool
  elemWord : List Bool
  scalar : ℕ
  deriving DecidableEq

private enc_structure encDHPSIROEntry : DHPSIROEntry where
  isBefore : encBool, isAt : encBool, query : encBits, elemWord : encBits, scalar : encNat

@[ext] private structure DHPSIROCaller (Desc : Type) where
  secParam : ℕ
  groupParameters : Desc
  vWord : List Bool
  idx : ℕ
  deriving DecidableEq

private enc_structure encDHPSIROCaller (Desc : Type) (encDesc : Desc ↪ List Bool) :
    DHPSIROCaller Desc where
  secParam : encUnary, groupParameters : encDesc, vWord : encBits, idx : encUnary

private abbrev dhpsiUnitEnc : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩

private abbrev dhpsiFindEntry (st : List DHPSIROEntry) (q : List Bool) : Option DHPSIROEntry :=
  st.find? fun e => e.query == q

private abbrev dhpsiEntryD (st : List DHPSIROEntry) (q : List Bool) : DHPSIROEntry :=
  (dhpsiFindEntry st q).getD ⟨false, false, [], [], 0⟩

private def dhpsiMaskAt (e : DHPSIROEntry) : DHPSIROEntry :=
  if e.isAt then { e with scalar := 0 } else e

private def dhpsiEraseEntries (st : List DHPSIROEntry) : List ((Unit × List Bool) × List Bool) :=
  st.map fun e => (((), e.query), e.elemWord)

private def dhpsiHasAtInKeep (xs : List (List Bool)) (st : List DHPSIROEntry) : Bool :=
  xs.any fun q => (dhpsiEntryD st q).isAt

@[local simp, local grind =] private theorem dhpsiMaskAt_query (e : DHPSIROEntry) :
    (dhpsiMaskAt e).query = e.query := by unfold dhpsiMaskAt; split_ifs <;> rfl

@[local simp, local grind =] private theorem dhpsiMaskAt_elemWord (e : DHPSIROEntry) :
    (dhpsiMaskAt e).elemWord = e.elemWord := by unfold dhpsiMaskAt; split_ifs <;> rfl

@[local simp, local grind =] private theorem dhpsiMaskAt_isAt (e : DHPSIROEntry) :
    (dhpsiMaskAt e).isAt = e.isAt := by unfold dhpsiMaskAt; split_ifs <;> rfl

@[local simp, local grind =] private theorem dhpsiMaskAt_isBefore (e : DHPSIROEntry) :
    (dhpsiMaskAt e).isBefore = e.isBefore := by unfold dhpsiMaskAt; split_ifs <;> rfl

@[local simp] private theorem find?_map_dhpsiMaskAt (st : List DHPSIROEntry) (q : List Bool) :
    dhpsiFindEntry (st.map dhpsiMaskAt) q = (dhpsiFindEntry st q).map dhpsiMaskAt := by
  rw [dhpsiFindEntry, List.find?_map]
  exact congrArg (fun p => (st.find? p).map dhpsiMaskAt) (funext fun _ => by simp)

@[local simp] private theorem dhpsiMaskAt_isSome (st : List DHPSIROEntry) (q : List Bool) :
    (dhpsiFindEntry (st.map dhpsiMaskAt) q).isSome = (dhpsiFindEntry st q).isSome := by simp

@[local simp] private theorem dhpsiMaskAt_getD_elemWord (st : List DHPSIROEntry) (q : List Bool) :
    (dhpsiEntryD (st.map dhpsiMaskAt) q).elemWord = (dhpsiEntryD st q).elemWord := by
  rw [dhpsiEntryD, dhpsiEntryD, find?_map_dhpsiMaskAt]; cases dhpsiFindEntry st q <;> simp

@[local simp] private theorem dhpsiHasAtInKeep_map_maskAt (xs : List (List Bool))
    (st : List DHPSIROEntry) :
    dhpsiHasAtInKeep xs (st.map dhpsiMaskAt) = dhpsiHasAtInKeep xs st := by
  unfold dhpsiHasAtInKeep
  refine congrArg (List.any xs) (funext fun q => ?_)
  rw [dhpsiEntryD, dhpsiEntryD, find?_map_dhpsiMaskAt]; cases dhpsiFindEntry st q <;> simp

@[local simp, local grind =] private theorem lookup_dhpsiEraseEntries (st : List DHPSIROEntry)
    (q : List Bool) :
    (dhpsiEraseEntries st).lookup ((), q) = (dhpsiFindEntry st q).map DHPSIROEntry.elemWord := by
  rw [dhpsiEraseEntries, List.lookup_eq_map_find?, List.find?_map, Option.map_map]
  rw [show ((fun e : (Unit × List Bool) × List Bool => ((), q) == e.1) ∘
        fun e : DHPSIROEntry => (((), e.query), e.elemWord)) = fun e => e.query == q from
      funext fun e => Bool.eq_iff_iff.mpr (by
        rw [Function.comp_apply, beq_iff_eq, beq_iff_eq, Prod.mk.injEq]
        exact ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩)]
  rfl

private noncomputable def dhpsiPPTOracle (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (request : Unit × List Bool)
    (st : List DHPSIROEntry) : ProbComp (List Bool × List DHPSIROEntry) :=
  if (dhpsiFindEntry st request.2).isSome then
    pure ((dhpsiEntryD st request.2).elemWord, st)
  else if decide (st.length = caller.idx) then
    pure (caller.vWord, ⟨false, true, request.2, caller.vWord, 0⟩ :: st)
  else do
    let r ← F.sampleExp caller.secParam caller.groupParameters
    let t := r % F.order caller.groupParameters
    let w := dhpsiBlindWord F caller.groupParameters t
      (F.encode caller.groupParameters (F.generator caller.groupParameters))
    return (w, ⟨decide (st.length < caller.idx), false, request.2, w, t⟩ :: st)

@[fun_prop] private theorem computableInPolyTime_findROEntry {γ : Type} {encIn : γ ↪ List Bool}
    {st : γ → List DHPSIROEntry} {q : γ → List Bool}
    (hst : ComputableInPolyTime st encIn (encList encDHPSIROEntry))
    (hq : ComputableInPolyTime q encIn encBits) :
    ComputableInPolyTime (fun c => dhpsiFindEntry (st c) (q c))
      encIn (encSilentOption encDHPSIROEntry) := by
  polytime

private theorem isPPTOn_dhpsiPPTOracle (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encHandlerCall (encDHPSIROCaller F.Desc F.encDesc) dhpsiUnitEnc
        (encList encDHPSIROEntry))
      (encProd encBits (encList encDHPSIROEntry))
      (fun ⟨caller, request, st⟩ => dhpsiPPTOracle F caller request st) := by
  let encIn := encHandlerCall (encDHPSIROCaller F.Desc F.encDesc) dhpsiUnitEnc
    (encList encDHPSIROEntry)
  have hcall := ComputableInPolyTime.id' (encIn := encIn)
  have hlen := ComputableInPolyTime.length_list' hcall.snd'.snd'
  have hidx := encDHPSIROCaller_idx_polyTime F.Desc F.encDesc hcall.fst'
  have heq : ComputableInPolyTime (fun p : DHPSIROCaller F.Desc × (Unit × List Bool) ×
      List DHPSIROEntry => decide (p.2.2.length = p.1.idx)) encIn encBool :=
    ComputableInPolyTime.bool_and.comp ((ComputableInPolyTime.unary_le.comp (hlen.prod hidx)).prod
      (ComputableInPolyTime.unary_le.comp (hidx.prod hlen))) |>.of_enc_eq fun _ => by
        simp [Nat.eq_iff_le_and_ge]
  unfold dhpsiPPTOracle
  refine IsPPTOn.cond (by polytime) (by ppt) (IsPPTOn.cond heq (by ppt) ?_)
  refine (F.isPPTOn_sampleExp (by polytime) (by polytime)).bind_with ?_
  have ht : ComputableInPolyTime
      (fun p : (DHPSIROCaller F.Desc × (Unit × List Bool) × List DHPSIROEntry) × ℕ =>
        p.2 % F.order p.1.1.groupParameters) (encProd encIn encNat) encNat :=
    ComputableInPolyTime.binary_mod' (by polytime) (by polytime)
  ppt

private noncomputable def dhpsiPPTOracleResources (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (req : List Bool) : ℕ :=
  let b := max caller.vWord.length (dhpsiHashLen F caller.groupParameters) +
    (encNat (F.order caller.groupParameters)).length + req.length
  8 * b + 128

private theorem computableInPolyTime_dhpsiPPTOracleResources (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : DHPSIROCaller F.Desc × List Bool =>
        dhpsiPPTOracleResources F p.1 p.2)
      (encProd (encDHPSIROCaller F.Desc F.encDesc) encBits) encUnary := by
  polytime [dhpsiPPTOracleResources]

private theorem dhpsiPPTOracle_preserve_cons (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (request : Unit × List Bool) (st : List DHPSIROEntry)
    (hinv : ∀ e ∈ st, e.elemWord.length ≤
      max caller.vWord.length (dhpsiHashLen F caller.groupParameters))
    {b₁ b₂ : Bool} {w : List Bool} {sc : ℕ}
    (hw : w.length ≤ max caller.vWord.length (dhpsiHashLen F caller.groupParameters))
    (hsc : (encNat sc).length ≤ (encNat (F.order caller.groupParameters)).length) :
    let e : DHPSIROEntry := ⟨b₁, b₂, request.2, w, sc⟩
    (∀ e' ∈ e :: st, e'.elemWord.length ≤
      max caller.vWord.length (dhpsiHashLen F caller.groupParameters)) ∧
      e.elemWord.length ≤ dhpsiPPTOracleResources F caller request.2 ∧
      (encList encDHPSIROEntry (e :: st)).length ≤
        (encList encDHPSIROEntry st).length + dhpsiPPTOracleResources F caller request.2 := by
  intro e
  have hlen : (encDHPSIROEntry e).length ≤
      2 * e.query.length + 2 * e.elemWord.length + 2 * (encNat e.scalar).length + 24 := by
    rw [encDHPSIROEntry_apply]; enc_len
  have hcons : (encList encDHPSIROEntry (e :: st)).length =
      2 * (encDHPSIROEntry e).length + 1 + (encList encDHPSIROEntry st).length := by
    rw [encList_cons, List.length_append, length_delimit]
  exact ⟨fun e' he' => (List.mem_cons.mp he').elim (fun h => h ▸ hw) (hinv e'),
    by dsimp [dhpsiPPTOracleResources, e]; omega,
    by dsimp only [dhpsiPPTOracleResources, e] at hlen hcons ⊢; omega⟩

private theorem dhpsiPPTOracle_preserve (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (request : Unit × List Bool) (st : List DHPSIROEntry)
    (hinv : ∀ e ∈ st, e.elemWord.length ≤
      max caller.vWord.length (dhpsiHashLen F caller.groupParameters))
    (res : List Bool × List DHPSIROEntry)
    (hmem : res ∈ (ProbComp.eval (dhpsiPPTOracle F caller request st)).support) :
    (∀ e ∈ res.2, e.elemWord.length ≤
      max caller.vWord.length (dhpsiHashLen F caller.groupParameters)) ∧
      res.1.length ≤ dhpsiPPTOracleResources F caller request.2 ∧
      (encList encDHPSIROEntry res.2).length ≤
        (encList encDHPSIROEntry st).length + dhpsiPPTOracleResources F caller request.2 := by
  unfold dhpsiPPTOracle at hmem; dsimp only at hmem
  by_cases hfound : (dhpsiFindEntry st request.2).isSome
  · simp only [hfound, ↓reduceIte] at hmem; supp_cases hmem
    rcases Option.isSome_iff_exists.mp hfound with ⟨e, he⟩
    have hlen := hinv e (List.mem_of_find?_eq_some he)
    rw [dhpsiEntryD, he, Option.getD_some]
    exact ⟨hinv, by dsimp only [dhpsiPPTOracleResources]; omega, Nat.le_add_right _ _⟩
  · simp only [hfound, Bool.false_eq_true, ↓reduceIte] at hmem
    by_cases hat : st.length = caller.idx
    · simp only [hat, decide_true, ↓reduceIte] at hmem; supp_cases hmem
      exact dhpsiPPTOracle_preserve_cons F caller request st hinv (le_max_left _ _)
        (length_encNat_mono (Nat.zero_le _))
    · simp only [hat, decide_false, Bool.false_eq_true, ↓reduceIte] at hmem
      supp_cases hmem with ⟨r, _, hres⟩; subst hres
      have hw : (dhpsiBlindWord F caller.groupParameters (r % F.order caller.groupParameters)
          (F.encode caller.groupParameters (F.generator caller.groupParameters))).length ≤
          max caller.vWord.length (dhpsiHashLen F caller.groupParameters) := by
        rw [dhpsiBlindWord_encode]
        exact (length_encode_le_dhpsiHashLen F caller.groupParameters _).trans (le_max_right _ _)
      exact dhpsiPPTOracle_preserve_cons F caller request st hinv hw
        (length_encNat_mono (Nat.mod_lt r (F.prime_order caller.groupParameters).pos).le)

private noncomputable def dhpsiPPTOracleInv (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (st : List DHPSIROEntry) : Bool :=
  st.all fun e =>
    decide (e.elemWord.length ≤ max caller.vWord.length (dhpsiHashLen F caller.groupParameters))

private theorem dhpsiPPTOracleInv_iff (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (st : List DHPSIROEntry) :
    dhpsiPPTOracleInv F caller st = true ↔
      ∀ e ∈ st, e.elemWord.length ≤
        max caller.vWord.length (dhpsiHashLen F caller.groupParameters) := by
  simp [dhpsiPPTOracleInv, List.all_eq_true]

@[fun_prop] private theorem computableInPolyTime_dhpsiPPTOracleInv
    (F : DecodablePrimeOrderGroupFamily) {γ : Type} {encIn : γ ↪ List Bool}
    {caller : γ → DHPSIROCaller F.Desc} {st : γ → List DHPSIROEntry}
    (hc : ComputableInPolyTime caller encIn (encDHPSIROCaller F.Desc F.encDesc))
    (hst : ComputableInPolyTime st encIn (encList encDHPSIROEntry)) :
    ComputableInPolyTime (fun c => dhpsiPPTOracleInv F (caller c) (st c)) encIn encBool := by
  polytime [dhpsiPPTOracleInv]

private theorem isPPTOn_runState_dhpsiPPTOracle (F : DecodablePrimeOrderGroupFamily)
    {Caller α β : Type} {encC : Caller ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {prog : α → FunctionOracleComp Unit β} (hprog : IsOraclePPTOn encA encB prog)
    {toCaller : Caller → DHPSIROCaller F.Desc} {prep : Caller → α}
    {init : Caller → List DHPSIROEntry}
    (htc : ComputableInPolyTime toCaller encC (encDHPSIROCaller F.Desc F.encDesc))
    (hprep : ComputableInPolyTime prep encC encA)
    (hinit : ComputableInPolyTime init encC (encList encDHPSIROEntry))
    (hinv : ∀ c, dhpsiPPTOracleInv F (toCaller c) (init c) = true) :
    IsPPTOn encC (encProd encB (encList encDHPSIROEntry))
      (fun c => ((prog (prep c)).runState (dhpsiPPTOracle F (toCaller c))).run (init c)) := by
  have hp1 := ComputableInPolyTime.id'
    (encIn := encHandlerCall encC dhpsiUnitEnc (encList encDHPSIROEntry))
  have hp2 := ComputableInPolyTime.id' (encIn := encProd encC encBits)
  refine IsOraclePPTOn.isPPTOn_runState (source := encA) (output := encB)
    (operationEncoding := dhpsiUnitEnc)
    (oracle := fun c req st => dhpsiPPTOracle F (toCaller c) req st)
    (resources := fun c req => dhpsiPPTOracleResources F (toCaller c) req)
    (invariant := fun c st => dhpsiPPTOracleInv F (toCaller c) st = true)
    hprog hprep ((isPPTOn_dhpsiPPTOracle F).preprocess ((htc.comp hp1.fst').prod hp1.snd'))
    hinit hinv ((computableInPolyTime_dhpsiPPTOracleResources F).comp
      ((htc.comp hp2.fst').prod hp2.snd')) fun c req st hs res hmem => ?_
  have hres := dhpsiPPTOracle_preserve F (toCaller c) req st
    ((dhpsiPPTOracleInv_iff F (toCaller c) st).mp hs) res hmem
  exact ⟨(dhpsiPPTOracleInv_iff F (toCaller c) res.2).mpr hres.1, hres.2.1, hres.2.2⟩

/-! ### Exact and unified chronological oracles and state-coupling simulation -/

private noncomputable def dhpsiExactOracle (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (vWord : List Bool) (idx : ℕ) (req : Unit × List Bool) (st : List DHPSIROEntry) :
    PMF (List Bool × List DHPSIROEntry) :=
  if (dhpsiFindEntry st req.2).isSome then
    PMF.pure ((dhpsiEntryD st req.2).elemWord, st)
  else if decide (st.length = idx) then
    PMF.pure (vWord, ⟨false, true, req.2, vWord, 0⟩ :: st)
  else
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun t =>
      let w := F.encode d (t • F.generator d)
      (w, ⟨decide (st.length < idx), false, req.2, w, t.val⟩ :: st)

private noncomputable def dhpsiUnifiedOracle (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (idx : ℕ) (req : Unit × List Bool) (st : List DHPSIROEntry) :
    PMF (List Bool × List DHPSIROEntry) :=
  if (dhpsiFindEntry st req.2).isSome then
    PMF.pure ((dhpsiEntryD st req.2).elemWord, st)
  else
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun t =>
      let w := F.encode d (t • F.generator d)
      (w, ⟨decide (st.length < idx), decide (st.length = idx), req.2, w, t.val⟩ :: st)

private theorem runWith_dhpsiUnifiedOracle_to_ro (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (idx : ℕ) {α : Type} (p : FunctionOracleComp Unit α) (st : List DHPSIROEntry) :
    (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) p st).map
        (fun z => (z.1, dhpsiEraseEntries z.2)) =
      ProbOracleComp.runWith (dhpsiROOracle F d) p (dhpsiEraseEntries st) := by
  refine ProbOracleComp.runWith_map_state (dhpsiUnifiedOracle F d idx) (dhpsiROOracle F d)
    dhpsiEraseEntries (fun ⟨u, q⟩ s => by
      cases u
      simp only [dhpsiUnifiedOracle, dhpsiROOracle, memoize, lookup_dhpsiEraseEntries]
      rcases h : dhpsiFindEntry s q with _ | e <;>
        simp [dhpsiEntryD, h, PMF.map, PMF.bind_bind, PMF.pure_bind, dhpsiEraseEntries]) p st

private def dhpsiEntryIdxInv (idx : ℕ) (st : List DHPSIROEntry) : Prop :=
  (st.map DHPSIROEntry.query).Nodup ∧
  ∀ i (hi : i < st.length),
    st[i].isAt = decide (st.length - 1 - i = idx) ∧
    st[i].isBefore = decide (st.length - 1 - i < idx)

private def dhpsiFullScalarInv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : List DHPSIROEntry) : Prop :=
  ∀ e ∈ st, e.elemWord = F.encode d ((e.scalar : ZMod (F.order d)) • F.generator d)

private theorem dhpsiEntryIdxInv_nil (idx : ℕ) : dhpsiEntryIdxInv idx [] :=
  ⟨by simp, fun _ hi => by cases hi⟩

private theorem dhpsiEntryIdxInv_cons {idx : ℕ} {st : List DHPSIROEntry}
    (hinv : dhpsiEntryIdxInv idx st) {q w : List Bool} {s : ℕ}
    (hn : q ∉ st.map DHPSIROEntry.query) :
    dhpsiEntryIdxInv idx (⟨decide (st.length < idx), decide (st.length = idx), q, w, s⟩ :: st) := by
  refine ⟨by simp [hn, hinv.1], fun i hi => ?_⟩
  cases i with
  | zero => simp
  | succ j =>
    have hj : j < st.length := by simpa using hi
    simpa only [List.getElem_cons_succ, List.length_cons, Nat.add_sub_cancel,
      show st.length - (j + 1) = st.length - 1 - j by omega] using hinv.2 j hj

private theorem dhpsiEntryIdxInv_find?_isAt_none_iff {idx : ℕ} {st : List DHPSIROEntry}
    (hinv : dhpsiEntryIdxInv idx st) : (st.find? (·.isAt)).isNone ↔ st.length ≤ idx := by
  rw [Option.isNone_iff_eq_none, List.find?_eq_none]
  refine ⟨fun h => by_contra fun hlt => ?_, fun hle e he => ?_⟩
  · have hi : st.length - 1 - idx < st.length := by omega
    have hat : st[st.length - 1 - idx].isAt = true := by
      rw [(hinv.2 _ hi).1]; exact decide_eq_true (by omega)
    simpa [hat] using h st[st.length - 1 - idx] (List.getElem_mem hi)
  · rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
    simp [(hinv.2 i hi).1, decide_eq_false (show st.length - 1 - i ≠ idx by omega)]

private theorem dhpsiEntryIdxInv_map_maskAt_eq {idx : ℕ} {st : List DHPSIROEntry}
    (hinv : dhpsiEntryIdxInv idx st) (hlen : st.length ≤ idx) : st.map dhpsiMaskAt = st :=
  List.ext_getElem (by simp) fun i hi _ => by
    have hf : st[i].isAt = false := by
      rw [(hinv.2 i (by simpa using hi)).1]; exact decide_eq_false (by omega)
    simp [dhpsiMaskAt, hf]

private theorem dhpsiEntryIdxInv_isBefore_not_isAt {idx : ℕ} {st : List DHPSIROEntry}
    (hinv : dhpsiEntryIdxInv idx st) {e : DHPSIROEntry} (he : e ∈ st)
    (hb : e.isBefore = true) : e.isAt = false := by
  rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
  have hlt : st.length - 1 - i < idx := of_decide_eq_true ((hinv.2 i hi).2.symm.trans hb)
  rw [(hinv.2 i hi).1]; exact decide_eq_false (by omega)

private theorem dhpsiEntryIdxInv_isAt_unique {idx : ℕ} {st : List DHPSIROEntry}
    (hinv : dhpsiEntryIdxInv idx st) {e₁ e₂ : DHPSIROEntry} (h₁ : e₁ ∈ st) (h₂ : e₂ ∈ st)
    (ha₁ : e₁.isAt = true) (ha₂ : e₂.isAt = true) : e₁ = e₂ := by
  rcases List.mem_iff_getElem.mp h₁ with ⟨i₁, hi₁, rfl⟩
  rcases List.mem_iff_getElem.mp h₂ with ⟨i₂, hi₂, rfl⟩
  have hk₁ : st.length - 1 - i₁ = idx := of_decide_eq_true ((hinv.2 i₁ hi₁).1.symm.trans ha₁)
  have hk₂ : st.length - 1 - i₂ = idx := of_decide_eq_true ((hinv.2 i₂ hi₂).1.symm.trans ha₂)
  have : i₁ = i₂ := by omega
  subst this; rfl

private theorem dhpsiQueryRank_eraseEntries_getElem {idx : ℕ} {st : List DHPSIROEntry}
    (hinv : dhpsiEntryIdxInv idx st) {i : ℕ} (hi : i < st.length) :
    dhpsiQueryRank (dhpsiEraseEntries st) st[i].query = st.length - 1 - i := by
  unfold dhpsiQueryRank dhpsiEraseEntries
  have hlen : (st.map fun e => (((), e.query), e.elemWord)).length = st.length := by simp
  have hr : st.length - 1 - i <
      (st.map fun e => (((), e.query), e.elemWord)).reverse.length := by
    rw [List.length_reverse, hlen]; omega
  refine (List.findIdx_eq hr).mpr ⟨by simp [List.getElem_reverse, hlen, show
      st.length - 1 - (st.length - 1 - i) = i by omega], fun j hj => ?_⟩
  simp only [List.getElem_reverse, hlen, List.getElem_map]
  refine beq_false_of_ne fun hq => ?_
  have hidx : st.length - 1 - j < st.length := by omega
  have hqm : (st.map DHPSIROEntry.query)[st.length - 1 - j]'(by simp [hidx]) =
      (st.map DHPSIROEntry.query)[i]'(by simp [hi]) := by simpa using hq
  have := (hinv.1.getElem_inj_iff (i := st.length - 1 - j) (j := i)).mp hqm
  omega

private theorem dhpsiEntryIdxInv_find?_query_getElem {st : List DHPSIROEntry}
    {q : List Bool} (hq : q ∈ st.map DHPSIROEntry.query) :
    ∃ (i : ℕ) (hi : i < st.length), dhpsiFindEntry st q = some st[i] ∧ st[i].query = q := by
  rcases List.mem_map.mp hq with ⟨e₀, he₀, rfl⟩
  have hsome : (dhpsiFindEntry st e₀.query).isSome :=
    List.find?_isSome.mpr ⟨e₀, he₀, beq_self_eq_true _⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨e, he⟩
  rcases List.mem_iff_getElem.mp (List.mem_of_find?_eq_some he) with ⟨i, hi, rfl⟩
  exact ⟨i, hi, he, beq_iff_eq.mp (List.find?_some (p := fun e : DHPSIROEntry =>
    e.query == e₀.query) he)⟩

private theorem dhpsiUnifiedOracle_entryIdxInv_step (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (idx : ℕ) (req : Unit × List Bool) (s : List DHPSIROEntry)
    (hs : dhpsiEntryIdxInv idx s) {a : List Bool} {s' : List DHPSIROEntry}
    (hm : (a, s') ∈ (dhpsiUnifiedOracle F d idx req s).support) : dhpsiEntryIdxInv idx s' := by
  simp only [dhpsiUnifiedOracle] at hm
  by_cases hf : (dhpsiFindEntry s req.2).isSome
  · simp only [hf, ↓reduceIte] at hm; supp_cases hm; exact hs
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hm; supp_cases hm with ⟨t, rfl, rfl⟩
    exact dhpsiEntryIdxInv_cons hs fun hm' => by
      rcases List.mem_map.mp hm' with ⟨e, he, hqe⟩
      exact hf (List.find?_isSome.mpr ⟨e, he, beq_iff_eq.mpr hqe⟩)

private theorem runWith_dhpsiUnifiedOracle_inv (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (idx : ℕ) {α : Type} (p : FunctionOracleComp Unit α) (st : List DHPSIROEntry)
    (hi : dhpsiEntryIdxInv idx st) (hs : dhpsiFullScalarInv F d st)
    {r : α} {st' : List DHPSIROEntry}
    (hm : (r, st') ∈ (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) p st).support) :
    dhpsiEntryIdxInv idx st' ∧ dhpsiFullScalarInv F d st' ∧ ∀ e ∈ st, e ∈ st' :=
  ProbOracleComp.runWith_invariant (dhpsiUnifiedOracle F d idx)
    (fun st' => dhpsiEntryIdxInv idx st' ∧ dhpsiFullScalarInv F d st' ∧ ∀ e ∈ st, e ∈ st')
    (fun req s ⟨hi', hs', hsub⟩ a s' hres => by
      have hi'' := dhpsiUnifiedOracle_entryIdxInv_step F d idx req s hi' hres
      simp only [dhpsiUnifiedOracle] at hres
      by_cases hf : (dhpsiFindEntry s req.2).isSome
      · simp only [hf, ↓reduceIte] at hres; supp_cases hres; exact ⟨hi'', hs', hsub⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hres; supp_cases hres with ⟨t, rfl, rfl⟩
        exact ⟨hi'', fun e he => (List.mem_cons.mp he).elim (fun h => by subst h; simp) (hs' e),
          fun e he => List.mem_cons_of_mem _ (hsub e he)⟩)
    p st ⟨hi, hs, fun _ h => h⟩ r st' hm

private theorem runWith_dhpsiUnifiedOracle_entryIdxInv (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (idx : ℕ) {α : Type} (p : FunctionOracleComp Unit α) (st : List DHPSIROEntry)
    (hi : dhpsiEntryIdxInv idx st) {r : α} {st' : List DHPSIROEntry}
    (hm : (r, st') ∈ (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) p st).support) :
    dhpsiEntryIdxInv idx st' :=
  ProbOracleComp.runWith_invariant (dhpsiUnifiedOracle F d idx) (dhpsiEntryIdxInv idx)
    (fun req s hs _ _ => dhpsiUnifiedOracle_entryIdxInv_step F d idx req s hs) p st hi r st' hm

private noncomputable def dhpsiRelate (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : List DHPSIROEntry) : PMF (ZMod (F.order d) × List DHPSIROEntry) :=
  match st.find? (·.isAt) with
  | some e => PMF.pure ((e.scalar : ZMod (F.order d)), st.map dhpsiMaskAt)
  | none => (PMF.uniformOfFintype (ZMod (F.order d))).map fun b => (b, st)

private theorem runWith_dhpsiExactOracle_prod (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (idx : ℕ) {α : Type} (p : FunctionOracleComp Unit α) (b : ZMod (F.order d))
    (s : List DHPSIROEntry) :
    ProbOracleComp.runWith (fun q (s' : ZMod (F.order d) × List DHPSIROEntry) =>
        (dhpsiExactOracle F d (F.encode d (s'.1 • F.generator d)) idx q s'.2).map
          fun z => (z.1, (s'.1, z.2))) p (b, s) =
      (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (b • F.generator d)) idx) p
        s).map fun (a, st) => (a, (b, st)) := by
  induction p using OracleComp.induction generalizing s with
  | pure a => simp [runWith_norm]
  | query_bind op cont ih =>
    rw [show PFunctor.FreeM.bind (OracleComp.query op) cont =
      (OracleComp.query op >>= cont) from rfl]
    cases op with
    | inl m =>
      simp only [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.sumHandler, PMF.map_bind, PMF.bind_map, Function.comp_apply]
      exact congrArg (PMF.bind _) (funext fun x => ih x s)
    | inr q =>
      simp only [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.sumHandler, PMF.map_bind, PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun z => ih z.1 z.2)

private theorem runWith_dhpsiUnifiedOracle_step (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (idx : ℕ) (req : Unit × List Bool) (s : List DHPSIROEntry)
    (hs : dhpsiEntryIdxInv idx s) :
    ((dhpsiUnifiedOracle F d idx req s).bind fun (a, s') => (dhpsiRelate F d s').map (a, ·)) =
      (dhpsiRelate F d s).bind fun st' =>
        (dhpsiExactOracle F d (F.encode d (st'.1 • F.generator d)) idx req st'.2).map
          fun z => (z.1, (st'.1, z.2)) := by
  dsimp only [dhpsiUnifiedOracle, dhpsiRelate]
  by_cases hf : (dhpsiFindEntry s req.2).isSome
  · simp only [hf, ↓reduceIte, PMF.pure_bind]
    rcases hfind : s.find? (·.isAt) with _ | e <;> rw [hfind]
    · simp only [dhpsiExactOracle, hf, ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def]
    · simp only [dhpsiExactOracle, dhpsiMaskAt_isSome, dhpsiMaskAt_getD_elemWord, hf, ↓reduceIte,
        PMF.map, PMF.pure_bind, Function.comp_def]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, PMF.bind_map]
    rcases hfind : s.find? (·.isAt) with _ | e
    · have hle : s.length ≤ idx := (dhpsiEntryIdxInv_find?_isAt_none_iff hs).mp (by simp [hfind])
      by_cases hat : s.length = idx
      · rw [hfind]
        simp only [hat, decide_true, decide_false, lt_irrefl, List.find?_cons, Bool.false_eq_true,
          ↓reduceIte, dhpsiMaskAt, List.map_cons, dhpsiEntryIdxInv_map_maskAt_eq hs hle,
          ZMod.natCast_zmod_val, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
          dhpsiExactOracle, hf]
      · have hlt : s.length < idx := Nat.lt_of_le_of_ne hle hat
        rw [hfind]
        simp only [hat, decide_false, hlt, decide_true, List.find?_cons, Bool.false_eq_true,
          ↓reduceIte, hfind, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
          dhpsiExactOracle, hf]
        rw [PMF.bind_comm]
    · have hlt_f : ¬ s.length ≤ idx := fun hle => by
        have := (dhpsiEntryIdxInv_find?_isAt_none_iff hs).mpr hle; simp [hfind] at this
      have hne : s.length ≠ idx := by omega
      have hlt : ¬ s.length < idx := by omega
      rw [hfind]
      simp only [hne, decide_false, hlt, List.find?_cons, Bool.false_eq_true, ↓reduceIte, hfind,
        List.map_cons, dhpsiMaskAt, List.length_map, dhpsiExactOracle, dhpsiMaskAt_isSome, hf,
        PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem runWith_dhpsiUnifiedOracle_to_exact_from (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (idx : ℕ) {α : Type} (p : FunctionOracleComp Unit α) (s₀ : List DHPSIROEntry)
    (hs₀ : dhpsiEntryIdxInv idx s₀) :
    ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) p s₀).bind fun (a, st) =>
        (dhpsiRelate F d st).map (a, ·)) =
      (dhpsiRelate F d s₀).bind fun st' =>
        (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (st'.1 • F.generator d)) idx) p
          st'.2).map fun (a, st) => (a, (st'.1, st)) := by
  have hsim := ProbOracleComp.runWith_simulation_of_invariant (dhpsiUnifiedOracle F d idx)
    (fun q s' => (dhpsiExactOracle F d (F.encode d (s'.1 • F.generator d)) idx q s'.2).map
      fun z => (z.1, (s'.1, z.2)))
    (dhpsiRelate F d) (dhpsiEntryIdxInv idx)
    (fun req s hs _ _ => dhpsiUnifiedOracle_entryIdxInv_step F d idx req s hs)
    (runWith_dhpsiUnifiedOracle_step F d idx) p s₀ hs₀
  exact hsim.trans (congrArg (PMF.bind _) (funext fun ⟨b, st⟩ =>
    runWith_dhpsiExactOracle_prod F d idx p b st))

private theorem advantage_runState_dhpsiPPTOracle_le (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (vWord : List Bool) (idx : ℕ) {α : Type}
    (p : FunctionOracleComp Unit α) {q : ℕ} (hq : p.IsQueryBounded q)
    (st : List DHPSIROEntry) (k : α × List DHPSIROEntry → Game) :
    Game.advantage
      ((ProbComp.eval ((p.runState (dhpsiPPTOracle F ⟨n, d, vWord, idx⟩)).run st)).bind k)
      ((ProbOracleComp.runWith (dhpsiExactOracle F d vWord idx) p st).bind k) ≤
      (q : ℝ≥0) / 2 ^ n := by
  rw [ProbOracleComp.eval_runState]
  induction hq generalizing st with
  | pure a q => simp [runWith_norm]
  | liftBind op cont q _ ih =>
    cases op with
    | inl m =>
      simp only [Sum.elim_inl, Nat.add_zero, ProbOracleComp.runWith, OracleComp.runWith_bind,
        OracleComp.runWith_query, OracleComp.sumHandler, pmf_norm]
      exact Game.advantage_bind_le_nnreal _ _ _ fun x => ih x st
    | inr r =>
      simp only [Sum.elim_inr]
      change Game.advantage
        ((ProbOracleComp.runWith
          (fun q s => ProbComp.eval (dhpsiPPTOracle F ⟨n, d, vWord, idx⟩ q s))
          (OracleComp.query (Sum.inr r) >>= cont) st).bind k)
        ((ProbOracleComp.runWith (dhpsiExactOracle F d vWord idx)
          (OracleComp.query (Sum.inr r) >>= cont) st).bind k) ≤ ((q + 1 : ℕ) : ℝ≥0) / 2 ^ n
      simp only [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.sumHandler, PMF.bind_bind]
      dsimp only [dhpsiPPTOracle, dhpsiExactOracle]
      by_cases hf : (dhpsiFindEntry st r.2).isSome
      · simp only [hf, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
        exact (ih _ st).trans (by gcongr; exact Nat.le_succ q)
      · by_cases hat : st.length = idx
        · simp only [hf, Bool.false_eq_true, ↓reduceIte, hat, decide_true,
            ProbComp.eval_pure, PMF.pure_bind]
          exact (ih _ _).trans (by gcongr; exact Nat.le_succ q)
        · simp only [hf, Bool.false_eq_true, ↓reduceIte, hat, decide_false,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_map]
          have hmid := F.advantage_bind_sampleExp_le n d fun t =>
            (ProbOracleComp.runWith (dhpsiExactOracle F d vWord idx)
              (cont (F.encode d (t • F.generator d)))
              (⟨decide (st.length < idx), false, r.2, F.encode d (t • F.generator d), t.val⟩ ::
                st)).bind k
          let mid : Game := (ProbComp.eval (F.sampleExp n d)).bind fun r₀ =>
            (ProbOracleComp.runWith (dhpsiExactOracle F d vWord idx)
              (cont (F.encode d ((r₀ : ZMod (F.order d)) • F.generator d)))
              (⟨decide (st.length < idx), false, r.2,
                F.encode d ((r₀ : ZMod (F.order d)) • F.generator d),
                (r₀ : ZMod (F.order d)).val⟩ :: st)).bind k
          have hfirst : Game.advantage
              ((ProbComp.eval (F.sampleExp n d)).bind fun r₀ =>
                (ProbOracleComp.runWith
                  (fun q s => ProbComp.eval (dhpsiPPTOracle F ⟨n, d, vWord, idx⟩ q s))
                  (cont (dhpsiBlindWord F d (r₀ % F.order d) (F.encode d (F.generator d))))
                  (⟨decide (st.length < idx), false, r.2,
                    dhpsiBlindWord F d (r₀ % F.order d) (F.encode d (F.generator d)),
                    r₀ % F.order d⟩ :: st)).bind k) mid ≤ (q : ℝ≥0) / 2 ^ n :=
            Game.advantage_bind_le_nnreal _ _ _ fun r₀ => by
              have hblind : dhpsiBlindWord F d (r₀ % F.order d) (F.encode d (F.generator d)) =
                  F.encode d ((r₀ : ZMod (F.order d)) • F.generator d) := by
                rw [dhpsiBlindWord_encode, ZMod.natCast_mod]
              simpa only [hblind, ZMod.val_natCast] using ih _ _
          exact ((Game.advantage_triangle _ mid _).trans (add_le_add hfirst hmid)).trans_eq
            (by rw [← add_div, ← Nat.cast_add_one])

/-! ### Keep/rand builders, DDH reduction `dhpsiSpecToDDH`, and PPT certificate -/

private def dhpsiBuildKeepEntries (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (uWord : List Bool) (localExp : ℕ) (xs : List (List Bool)) (st : List DHPSIROEntry) :
    List (List Bool × List Bool × List Bool × List Bool) :=
  xs.map fun q =>
    let e := (dhpsiFindEntry st q).getD ⟨false, false, q, [], 0⟩
    (q, e.elemWord, dhpsiBlindWord F d e.scalar uWord,
      dhpsiBlindWord F d (localExp * e.scalar) uWord)

@[fun_prop] private theorem computableInPolyTime_dhpsiBuildKeepEntries
    (F : DecodablePrimeOrderGroupFamily) {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {uWord : γ → List Bool} {localExp : γ → ℕ}
    {xs : γ → List (List Bool)} {st : γ → List DHPSIROEntry}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hu : ComputableInPolyTime uWord encIn encBits)
    (hl : ComputableInPolyTime localExp encIn encNat)
    (hxs : ComputableInPolyTime xs encIn (encList encBits))
    (hst : ComputableInPolyTime st encIn (encList encDHPSIROEntry)) :
    ComputableInPolyTime
      (fun c => dhpsiBuildKeepEntries F (d c) (uWord c) (localExp c) (xs c) (st c))
      encIn encDHPSIKeepEntries := by
  polytime [dhpsiBuildKeepEntries]

@[fun_prop] private theorem computableInPolyTime_dhpsiHasAtInKeep {γ : Type}
    {encIn : γ ↪ List Bool} {xs : γ → List (List Bool)} {st : γ → List DHPSIROEntry}
    (hxs : ComputableInPolyTime xs encIn (encList encBits))
    (hst : ComputableInPolyTime st encIn (encList encDHPSIROEntry)) :
    ComputableInPolyTime (fun c => dhpsiHasAtInKeep (xs c) (st c)) encIn encBool := by
  polytime [dhpsiHasAtInKeep]

private noncomputable def dhpsiBuildRandWord (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (uWord wWord : List Bool) (st : List DHPSIROEntry)
    (y : List Bool) : ProbComp (List Bool) :=
  if (dhpsiFindEntry st y).isSome then
    let e := dhpsiEntryD st y
    if e.isBefore then pure (dhpsiBlindWord F d e.scalar uWord)
    else if e.isAt then pure wWord
    else (fun r => dhpsiBlindWord F d r (F.encode d (F.generator d))) <$> F.sampleExp n d
  else (fun r => dhpsiBlindWord F d r (F.encode d (F.generator d))) <$> F.sampleExp n d

private theorem isPPTOn_dhpsiBuildRandWords (F : DecodablePrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc} {uWord wWord : γ → List Bool}
    {st : γ → List DHPSIROEntry} {xs : γ → List (List Bool)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hu : ComputableInPolyTime uWord encIn encBits)
    (hw : ComputableInPolyTime wWord encIn encBits)
    (hst : ComputableInPolyTime st encIn (encList encDHPSIROEntry))
    (hxs : ComputableInPolyTime xs encIn (encList encBits)) :
    IsPPTOn encIn (encList encBits)
      (fun c => (xs c).mapM (dhpsiBuildRandWord F (n c) (d c) (uWord c) (wWord c) (st c))) := by
  refine IsPPTOn.mapMWith (element := encBits) (output := encBits) ?_ hxs
  unfold dhpsiBuildRandWord
  have hsamp : IsPPTOn (encProd encIn encBits) encBits (fun p =>
      (fun r => dhpsiBlindWord F (d p.1) r (F.encode (d p.1) (F.generator (d p.1)))) <$>
        F.sampleExp (n p.1) (d p.1)) :=
    (F.isPPTOn_sampleExp (by polytime) (by polytime)).map_with (by polytime)
  exact IsPPTOn.cond (by polytime)
    (IsPPTOn.cond (by polytime) (by ppt) (IsPPTOn.cond (by polytime) (by ppt) hsamp)) hsamp

@[ext] private structure DHPSIDDHArgs (Desc : Type) where
  secParam : ℕ
  groupParameters : Desc
  uWord : List Bool
  vWord : List Bool
  wWord : List Bool
  idx : ℕ
  choice : DHPSIChoice
  localExp : ℕ
  st1 : List DHPSIROEntry
  deriving DecidableEq

private enc_structure encDHPSIDDHArgs (Desc : Type) (encDesc : Desc ↪ List Bool) :
    DHPSIDDHArgs Desc where
  secParam : encUnary, groupParameters : encDesc, uWord : encBits, vWord : encBits,
  wWord : encBits, idx : encUnary, choice : encDHPSIChoice, localExp : encNat,
  st1 : (encList encDHPSIROEntry)

private theorem isOraclePPTOn_dhpsiSpecStage1 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) :
    IsOraclePPTOn (encDHPSISetupInput F.encDesc) (encProd encDHPSIChoice encDHPSIHashPairs)
      (fun p : ℕ × F.Desc => dhpsiSpecStage1 F spec p.1 p.2) := by
  have hk := spec.hkeep_poly
  unfold dhpsiSpecStage1
  exact spec.henv.1.bind_with
    ((isOraclePPTOn_dhpsiQueryHashes (by polytime) (by polytime)).bind_with (by ppt))

private noncomputable def dhpsiGuardSt (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (st : List DHPSIROEntry) : List DHPSIROEntry :=
  if dhpsiPPTOracleInv F caller st then st else []

@[fun_prop] private theorem computableInPolyTime_dhpsiGuardSt
    (F : DecodablePrimeOrderGroupFamily) {γ : Type} {encIn : γ ↪ List Bool}
    {caller : γ → DHPSIROCaller F.Desc} {st : γ → List DHPSIROEntry}
    (hc : ComputableInPolyTime caller encIn (encDHPSIROCaller F.Desc F.encDesc))
    (hst : ComputableInPolyTime st encIn (encList encDHPSIROEntry)) :
    ComputableInPolyTime (fun c => dhpsiGuardSt F (caller c) (st c))
      encIn (encList encDHPSIROEntry) := by
  polytime [dhpsiGuardSt]

private theorem dhpsiPPTOracleInv_guard (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (st : List DHPSIROEntry) :
    dhpsiPPTOracleInv F caller (dhpsiGuardSt F caller st) = true := by
  unfold dhpsiGuardSt; split_ifs with h
  · exact h
  · simp [dhpsiPPTOracleInv]

@[local simp] private theorem dhpsiGuardSt_of_inv (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (st : List DHPSIROEntry)
    (h : dhpsiPPTOracleInv F caller st = true) : dhpsiGuardSt F caller st = st := by
  simp [dhpsiGuardSt, h]

private noncomputable def dhpsiSpecAfterStage1 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (args : DHPSIDDHArgs F.Desc) : ProbComp Bool := do
  if dhpsiHasAtInKeep (spec.keepQueries args.choice) args.st1 then
    return false
  else
    let caller : DHPSIROCaller F.Desc :=
      ⟨args.secParam, args.groupParameters, args.vWord, args.idx⟩
    let st₁' := dhpsiGuardSt F caller args.st1
    let (_, st₂) ← ((dhpsiQueryHashes (dhpsiHashLen F args.groupParameters)
      (spec.randQueries args.choice)).runState (dhpsiPPTOracle F caller)).run st₁'
    let randWords ← (spec.randQueries args.choice).mapM
      (dhpsiBuildRandWord F args.secParam args.groupParameters args.uWord args.wWord st₂)
    let keepEntries := dhpsiBuildKeepEntries F args.groupParameters args.uWord args.localExp
      (spec.keepQueries args.choice) st₁'
    let gIn := spec.buildGuessInput
      ⟨args.secParam, args.groupParameters, args.choice, args.localExp, keepEntries, randWords⟩
    let (b, _) ← ((spec.env.guess gIn).runState (dhpsiPPTOracle F caller)).run
      (dhpsiGuardSt F caller st₂)
    return b

private noncomputable def dhpsiSpecToDDH (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (Q : ℕ → ℕ) : F.DDHDistinguisher := fun n d u v w => do
  let idx ← ProbComp.sampleModIndex (n + (encNat (Q n)).length) (Q n)
  let caller : DHPSIROCaller F.Desc := ⟨n, d, F.encode d v, idx⟩
  let ((choice, _), st₁) ←
    ((dhpsiSpecStage1 F spec n d).runState (dhpsiPPTOracle F caller)).run []
  let localExp ← F.sampleNonzeroExp n d
  dhpsiSpecAfterStage1 F spec
    ⟨n, d, F.encode d u, F.encode d v, F.encode d w, idx, choice, localExp, st₁⟩

private theorem isPPTOn_dhpsiSpecAfterStage1 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) :
    IsPPTOn (encDHPSIDDHArgs F.Desc F.encDesc) encBool (dhpsiSpecAfterStage1 F spec) := by
  have hkeep := spec.hkeep_poly; have hrand := spec.hrand_poly; have hbuild := spec.hbuild_poly
  unfold dhpsiSpecAfterStage1
  refine IsPPTOn.cond (by polytime) (by ppt) ?_
  have hprog := isOraclePPTOn_dhpsiQueryHashes
    (ComputableInPolyTime.fst encUnary (encList encBits))
    (ComputableInPolyTime.snd encUnary (encList encBits))
  refine (isPPTOn_runState_dhpsiPPTOracle F hprog
    (toCaller := fun a : DHPSIDDHArgs F.Desc =>
      ⟨a.secParam, a.groupParameters, a.vWord, a.idx⟩)
    (prep := fun a : DHPSIDDHArgs F.Desc =>
      (dhpsiHashLen F a.groupParameters, spec.randQueries a.choice))
    (init := fun a : DHPSIDDHArgs F.Desc =>
      dhpsiGuardSt F ⟨a.secParam, a.groupParameters, a.vWord, a.idx⟩ a.st1)
    (by polytime) (by polytime) (by polytime)
    (fun a => dhpsiPPTOracleInv_guard F _ a.st1)).bind_with ?_
  refine (isPPTOn_dhpsiBuildRandWords F (by polytime) (by polytime) (by polytime) (by polytime)
    (by polytime) (by polytime)).bind_with ?_
  refine ((isPPTOn_runState_dhpsiPPTOracle F spec.henv.2
    (toCaller := fun c => ⟨c.1.1.secParam, c.1.1.groupParameters, c.1.1.vWord, c.1.1.idx⟩)
    (prep := fun c => spec.buildGuessInput ⟨c.1.1.secParam, c.1.1.groupParameters, c.1.1.choice,
      c.1.1.localExp, dhpsiBuildKeepEntries F c.1.1.groupParameters c.1.1.uWord c.1.1.localExp
        (spec.keepQueries c.1.1.choice)
        (dhpsiGuardSt F ⟨c.1.1.secParam, c.1.1.groupParameters, c.1.1.vWord, c.1.1.idx⟩
          c.1.1.st1), c.2⟩)
    (init := fun c =>
      dhpsiGuardSt F ⟨c.1.1.secParam, c.1.1.groupParameters, c.1.1.vWord, c.1.1.idx⟩ c.1.2.2)
    (by polytime) (by polytime) (by polytime)
    (fun c => dhpsiPPTOracleInv_guard F _ c.1.2.2)).map_with
      (f := fun _ (res : Bool × List DHPSIROEntry) => res.1) (by polytime)).congr fun _ => by
        simp only [map_eq_bind_pure_comp, Function.comp_def]

attribute [local fun_prop] PrimeOrderGroupFamily.encDDHInput_secParam_polyTime
  PrimeOrderGroupFamily.encDDHInput_groupParameters_polyTime
  PrimeOrderGroupFamily.encDDHInput_leftPublic_polyTime
  PrimeOrderGroupFamily.encDDHInput_rightPublic_polyTime
  PrimeOrderGroupFamily.encDDHInput_candidateShared_polyTime

private theorem isPPT_dhpsiSpecToDDH (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) {Q : ℕ → ℕ}
    (hQ : ComputableInPolyTime Q encUnary encUnary) :
    (dhpsiSpecToDDH F spec Q).IsPPT := by
  unfold PrimeOrderGroupFamily.DDHDistinguisher.IsPPT
    CyclicGroupFamily.DDHDistinguisherFor.IsPPTWith dhpsiSpecToDDH
  refine (isPPTOn_sampleModIndex (by polytime) (by polytime)).bind_with ?_
  refine (isPPTOn_runState_dhpsiPPTOracle F (isOraclePPTOn_dhpsiSpecStage1 F spec)
    (toCaller := fun p : F.DDHInput × ℕ =>
      ⟨p.1.secParam, p.1.groupParameters, F.encode p.1.groupParameters p.1.rightPublic, p.2⟩)
    (prep := fun p : F.DDHInput × ℕ => (p.1.secParam, p.1.groupParameters))
    (by polytime) (by polytime) (.const []) (fun _ => rfl)).bind_with ?_
  refine (F.isPPTOn_sampleNonzeroExp (by polytime) (by polytime)).bind_with ?_
  exact (isPPTOn_dhpsiSpecAfterStage1 F spec).preprocess (by polytime)

/-! ### Exact and unified hybrid games and equivalence to DDH triples -/

private noncomputable def dhpsiEntryRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (u : F.Carrier d) (atWord : DHPSIROEntry → List Bool)
    (st : List DHPSIROEntry) (y : List Bool) : PMF (List Bool) :=
  if (dhpsiFindEntry st y).isSome then
    let e := dhpsiEntryD st y
    if e.isBefore then PMF.pure (F.encode d ((e.scalar : ZMod (F.order d)) • u))
    else if e.isAt then PMF.pure (atWord e)
    else dhpsiUniformElem F d
  else dhpsiUniformElem F d

private noncomputable abbrev dhpsiExactRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (u w : F.Carrier d) : List DHPSIROEntry → List Bool → PMF (List Bool) :=
  dhpsiEntryRandWord F d u (fun _ => F.encode d w)

private noncomputable abbrev dhpsiUnifiedRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (isReal : Bool) (a cRand : ZMod (F.order d)) :
    List DHPSIROEntry → List Bool → PMF (List Bool) :=
  dhpsiEntryRandWord F d (a • F.generator d) fun e =>
    F.encode d ((if isReal then a * (e.scalar : ZMod (F.order d)) else cRand) • F.generator d)

private noncomputable def dhpsiSpecChronGame (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V)
    (oracle : Unit × List Bool → StateT (List DHPSIROEntry) PMF (List Bool))
    (randWord : List DHPSIROEntry → List Bool → PMF (List Bool)) (uWord : List Bool)
    (n : ℕ) (d : F.Desc) : Game := do
  let ((choice, _), st₁) ← ProbOracleComp.runWith oracle (dhpsiSpecStage1 F spec n d) []
  let localExp ← ProbComp.eval (F.sampleNonzeroExp n d)
  if dhpsiHasAtInKeep (spec.keepQueries choice) st₁ then PMF.pure false
  else
    dhpsiSpecStage23 F spec oracle randWord
      (dhpsiBuildKeepEntries F d uWord localExp (spec.keepQueries choice) st₁)
      n d choice localExp st₁

private noncomputable abbrev dhpsiSpecIdxTripleGame (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d) (idx : ℕ) : Game :=
  dhpsiSpecChronGame F spec (dhpsiExactOracle F d (F.encode d v) idx)
    (dhpsiExactRandWord F d u w) (F.encode d u) n d

private noncomputable def dhpsiSpecIdxExact (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (isReal : Bool) (idx n : ℕ) (d : F.Desc) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let b ← PMF.uniformOfFintype (ZMod (F.order d))
  let c ← if isReal then PMF.pure (a * b) else PMF.uniformOfFintype (ZMod (F.order d))
  dhpsiSpecIdxTripleGame F spec n d (a • F.generator d) (b • F.generator d)
    (c • F.generator d) idx

private noncomputable def dhpsiSpecUnifiedGame (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (isReal : Bool) (idx n : ℕ) (d : F.Desc) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let cRand ← PMF.uniformOfFintype (ZMod (F.order d))
  dhpsiSpecChronGame F spec (dhpsiUnifiedOracle F d idx)
    (dhpsiUnifiedRandWord F d isReal a cRand) (F.encode d (a • F.generator d)) n d

private theorem dhpsiBuildKeepEntries_map_maskAt (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (uWord : List Bool) (localExp : ℕ) (xs : List (List Bool))
    (st : List DHPSIROEntry) (hkeep : dhpsiHasAtInKeep xs st = false) :
    dhpsiBuildKeepEntries F d uWord localExp xs (st.map dhpsiMaskAt) =
      dhpsiBuildKeepEntries F d uWord localExp xs st := by
  refine List.map_congr_left fun q hq => ?_
  have hnot : (dhpsiEntryD st q).isAt = false := Bool.eq_false_iff.mpr fun htrue => by
    have hany : dhpsiHasAtInKeep xs st = true := List.any_eq_true.mpr ⟨q, hq, htrue⟩
    rw [hany] at hkeep; cases hkeep
  rw [find?_map_dhpsiMaskAt]
  cases h : dhpsiFindEntry st q with
  | none => rfl
  | some e => simp only [dhpsiEntryD, h, Option.getD_some] at hnot; simp [dhpsiMaskAt, hnot]

private theorem dhpsiUnifiedRandWord_eq_exactRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (isReal : Bool) (a cRand : ZMod (F.order d)) {idx : ℕ}
    {st : List DHPSIROEntry} (hinv : dhpsiEntryIdxInv idx st) {b : ZMod (F.order d)}
    {st' : List DHPSIROEntry} (hrel : (b, st') ∈ (dhpsiRelate F d st).support) (y : List Bool) :
    dhpsiUnifiedRandWord F d isReal a cRand st y =
      dhpsiExactRandWord F d (a • F.generator d)
        ((if isReal then a * b else cRand) • F.generator d) st' y := by
  dsimp only [dhpsiRelate] at hrel
  rcases hfat : st.find? (·.isAt) with _ | eAt <;> rw [hfat] at hrel
  · supp_cases hrel with ⟨_, _, rfl⟩
    dsimp only [dhpsiUnifiedRandWord, dhpsiExactRandWord, dhpsiEntryRandWord, dhpsiEntryD]
    rcases hfy : dhpsiFindEntry st y with _ | eY
    · simp
    · have haY : eY.isAt = false := Bool.eq_false_iff.mpr
        (by simpa using List.find?_eq_none.mp hfat eY (List.mem_of_find?_eq_some hfy))
      cases hb : eY.isBefore <;> simp [hb, haY]
  · supp_cases hrel with ⟨rfl, rfl⟩
    have haAt : eAt.isAt = true := by simpa using List.find?_some hfat
    dsimp only [dhpsiUnifiedRandWord, dhpsiExactRandWord, dhpsiEntryRandWord, dhpsiEntryD]
    rw [find?_map_dhpsiMaskAt]
    rcases hfy : dhpsiFindEntry st y with _ | eY
    · simp
    · have heY := List.mem_of_find?_eq_some hfy
      cases hb : eY.isBefore
      · cases ha : eY.isAt
        · simp [hb, ha, dhpsiMaskAt]
        · have heq := dhpsiEntryIdxInv_isAt_unique hinv heY (List.mem_of_find?_eq_some hfat) ha haAt
          subst heq; cases isReal <;> simp [hb, ha, dhpsiMaskAt]
      · have haY := dhpsiEntryIdxInv_isBefore_not_isAt hinv heY hb
        simp [hb, dhpsiMaskAt, haY]

private theorem dhpsiSpecStage3_unified_eq_relate (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (d : F.Desc) (idx : ℕ)
    (gIn : DHPSIGuessInput F.Desc V) {st₂ : List DHPSIROEntry} (hi₂ : dhpsiEntryIdxInv idx st₂) :
    (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (spec.env.guess gIn) st₂).map Prod.fst =
      (dhpsiRelate F d st₂).bind fun st' =>
        (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (st'.1 • F.generator d)) idx)
          (spec.env.guess gIn) st'.2).map Prod.fst := by
  have h1 := congrArg (PMF.map Prod.fst)
    (runWith_dhpsiUnifiedOracle_to_exact_from F d idx (spec.env.guess gIn) st₂ hi₂)
  simpa only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.bind_const] using h1

private theorem dhpsiSpecStage2_unified_eq_relate (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (idx n : ℕ) (d : F.Desc) (isReal : Bool)
    (a cRand : ZMod (F.order d)) (choice : DHPSIChoice) (localExp : ℕ)
    (st₁ : List DHPSIROEntry) (hi₁ : dhpsiEntryIdxInv idx st₁) :
    let keep := dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp
      (spec.keepQueries choice) st₁
    dhpsiSpecStage23 F spec (dhpsiUnifiedOracle F d idx)
        (dhpsiUnifiedRandWord F d isReal a cRand) keep n d choice localExp st₁ =
      (dhpsiRelate F d st₁).bind fun st₁' =>
        dhpsiSpecStage23 F spec (dhpsiExactOracle F d (F.encode d (st₁'.1 • F.generator d)) idx)
          (dhpsiExactRandWord F d (a • F.generator d)
            ((if isReal then a * st₁'.1 else cRand) • F.generator d))
          keep n d choice localExp st₁'.2 := by
  intro keep
  let gOf (rw : List (List Bool)) := spec.buildGuessInput ⟨n, d, choice, localExp, keep, rw⟩
  let K (st' : ZMod (F.order d) × List DHPSIROEntry) : Game :=
    ((spec.randQueries choice).mapM (dhpsiExactRandWord F d (a • F.generator d)
      ((if isReal then a * st'.1 else cRand) • F.generator d) st'.2)).bind fun rw =>
        (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (st'.1 • F.generator d)) idx)
          (spec.env.guess (gOf rw)) st'.2).map Prod.fst
  trans ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind fun res =>
        (dhpsiRelate F d res.2).bind K)
  · refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, st₂⟩ hm => ?_
    have hi₂ := runWith_dhpsiUnifiedOracle_entryIdxInv F d idx _ st₁ hi₁ hm
    trans (((spec.randQueries choice).mapM (dhpsiUnifiedRandWord F d isReal a cRand st₂)).bind
        fun rw => (dhpsiRelate F d st₂).bind fun st' =>
          (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (st'.1 • F.generator d)) idx)
            (spec.env.guess (gOf rw)) st'.2).map Prod.fst)
    · exact congrArg (PMF.bind _) (funext fun rw =>
        dhpsiSpecStage3_unified_eq_relate F spec d idx (gOf rw) hi₂)
    · rw [PMF.bind_comm]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨b, st'⟩ hrel =>
        congrArg (PMF.bind · _) (mapM_pmf_congr fun y _ =>
          dhpsiUnifiedRandWord_eq_exactRandWord F d isReal a cRand hi₂ hrel y)
  · have hsim := congrArg (PMF.bind · fun z => K z.2)
      (runWith_dhpsiUnifiedOracle_to_exact_from F d idx
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁ hi₁)
    simpa only [dhpsiSpecStage23, Bind.bind, pmf_norm, Function.comp_def] using hsim

private theorem dhpsiSpecUnifiedGame_eq_dhpsiSpecIdxExact (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (isReal : Bool) (idx n : ℕ) (d : F.Desc) :
    dhpsiSpecUnifiedGame F spec isReal idx n d = dhpsiSpecIdxExact F spec isReal idx n d := by
  have hinner : ∀ a cRand : ZMod (F.order d),
      dhpsiSpecChronGame F spec (dhpsiUnifiedOracle F d idx)
        (dhpsiUnifiedRandWord F d isReal a cRand) (F.encode d (a • F.generator d)) n d =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        dhpsiSpecIdxTripleGame F spec n d (a • F.generator d) (b • F.generator d)
          ((if isReal then a * b else cRand) • F.generator d) idx := fun a cRand => by
    let F_ex (b : ZMod (F.order d)) (res : (DHPSIChoice × List (List Bool × List Bool)) ×
        List DHPSIROEntry) : Game :=
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun localExp =>
        if dhpsiHasAtInKeep (spec.keepQueries res.1.1) res.2 then PMF.pure false
        else dhpsiSpecStage23 F spec (dhpsiExactOracle F d (F.encode d (b • F.generator d)) idx)
          (dhpsiExactRandWord F d (a • F.generator d)
            ((if isReal then a * b else cRand) • F.generator d))
          (dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp
            (spec.keepQueries res.1.1) res.2) n d res.1.1 localExp res.2
    trans ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
        (dhpsiSpecStage1 F spec n d) []).bind fun res =>
          (dhpsiRelate F d res.2).bind fun st₁' => F_ex st₁'.1 (res.1, st₁'.2))
    · refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨choice, _⟩, st₁⟩ hm => ?_
      have hi₁ := runWith_dhpsiUnifiedOracle_entryIdxInv F d idx _ [] (dhpsiEntryIdxInv_nil idx) hm
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun localExp => ?_)
      have hrel_keep : ∀ st₁' ∈ (dhpsiRelate F d st₁).support,
          dhpsiHasAtInKeep (spec.keepQueries choice) st₁'.2 =
            dhpsiHasAtInKeep (spec.keepQueries choice) st₁ ∧
          (dhpsiHasAtInKeep (spec.keepQueries choice) st₁ = false →
            dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp
              (spec.keepQueries choice) st₁'.2 =
            dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp
              (spec.keepQueries choice) st₁) := by
        intro st₁' hrel; dsimp only [dhpsiRelate] at hrel
        rcases hfat : st₁.find? (·.isAt) with _ | _ <;> rw [hfat] at hrel
        · supp_cases hrel with ⟨_, rfl⟩; exact ⟨rfl, fun _ => rfl⟩
        · supp_cases hrel; exact ⟨by simp, fun hkf =>
            dhpsiBuildKeepEntries_map_maskAt F d _ localExp _ st₁ hkf⟩
      by_cases hkeep : dhpsiHasAtInKeep (spec.keepQueries choice) st₁
      · simp only [hkeep, ↓reduceIte]
        exact ((Probability.PMF.bind_congr_on_support _ _ _ fun st₁' hr => by
          simp [(hrel_keep st₁' hr).1, hkeep]).trans (PMF.bind_const _ _)).symm
      · have hkf := Bool.eq_false_iff.mpr hkeep
        simp only [hkf, Bool.false_eq_true, ↓reduceIte]
        exact (dhpsiSpecStage2_unified_eq_relate F spec idx n d isReal a cRand choice localExp
          st₁ hi₁).trans (Probability.PMF.bind_congr_on_support _ _ _ fun st₁' hr => by
            obtain ⟨h1, h2⟩ := hrel_keep st₁' hr; simp [h1, hkf, h2 hkf])
    · have hsim := congrArg (PMF.bind · fun z => F_ex z.2.1 (z.1, z.2.2))
        (runWith_dhpsiUnifiedOracle_to_exact_from F d idx (dhpsiSpecStage1 F spec n d) []
          (dhpsiEntryIdxInv_nil idx))
      simpa only [dhpsiRelate, List.find?_nil, dhpsiSpecChronGame, Bind.bind,
        pmf_norm, Function.comp_def] using hsim
  dsimp only [dhpsiSpecUnifiedGame, dhpsiSpecIdxExact, Bind.bind, Pure.pure]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  cases isReal
  · simp_rw [hinner a]; simp only [Bool.false_eq_true, ↓reduceIte]; pmf_swap
  · simp_rw [hinner a]; simp only [↓reduceIte, PMF.bind_const, PMF.pure_bind]

/-! ### Hybrid telescoping between `dhpsiSpecUnifiedGame` and `dhpsiHybridGame` -/

private theorem bind_mapM_single_special {α β γ : Type} (μ : PMF α) (sp : β → Bool)
    (f : α → β → PMF γ) (g : β → PMF γ) (h : α → γ)
    (hnormal : ∀ x, sp x = false → ∀ c, f c x = g x)
    (hspecial : ∀ x, sp x = true → (∀ c, f c x = PMF.pure (h c)) ∧ g x = μ.map h)
    (ys : List β) (hc : ys.countP sp ≤ 1) :
    μ.bind (fun c => ys.mapM (f c)) = ys.mapM g := by
  induction ys with
  | nil => simp [PMF.bind_const]
  | cons y ys ih =>
    simp only [List.mapM_cons, Bind.bind, Pure.pure, List.countP_cons] at hc ⊢
    cases hy : sp y
    · simp only [hy] at hc; simp only [hnormal y hy]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind (g y)) (funext fun b => ?_)
      change (μ.bind fun c => (ys.mapM (f c)).map (b :: ·)) = (ys.mapM g).map (b :: ·)
      rw [← PMF.map_bind, ih hc]
    · simp only [hy, ↓reduceIte] at hc
      have hrest : ∀ c, ys.mapM (f c) = ys.mapM g := fun c => mapM_pmf_congr fun x hx =>
        hnormal x (Bool.eq_false_iff.mpr fun hxt => by
          have := List.countP_pos_iff.mpr ⟨x, hx, hxt⟩; omega) c
      obtain ⟨hfc, hgy⟩ := hspecial y hy
      simp only [hfc, hrest, PMF.pure_bind, hgy, pmf_norm, Function.comp_def]

private theorem countP_le_one_of_nodup_unique {α : Type} (p : α → Bool) {xs : List α}
    (hn : xs.Nodup) (hu : ∀ x ∈ xs, ∀ y ∈ xs, p x = true → p y = true → x = y) :
    xs.countP p ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons, List.countP_cons] at hn ⊢
    cases hx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih hn.2 fun a ha b hb =>
        hu a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    · have h0 : xs.countP p = 0 := List.countP_eq_zero.mpr fun y hy hyp =>
        hn.1 (hu x List.mem_cons_self y (List.mem_cons_of_mem _ hy) hx hyp ▸ hy)
      simp [h0]

private theorem mem_map_query_of_erase_pairs {qs : List (List Bool)}
    {ps : List (List Bool × List Bool)} {st : List DHPSIROEntry}
    (hfst : ps.map Prod.fst = qs)
    (hpairs : ∀ p ∈ ps, (((), p.1), p.2) ∈ dhpsiEraseEntries st) :
    ∀ q ∈ qs, q ∈ st.map DHPSIROEntry.query := fun q hq => by
  rcases List.mem_map.mp (hfst ▸ hq) with ⟨p, hp, rfl⟩
  have hmem := hpairs p hp
  simp only [dhpsiEraseEntries, List.mem_map, Prod.mk.injEq] at hmem
  rcases hmem with ⟨e, he, ⟨-, hqp⟩, _⟩
  exact hqp ▸ List.mem_map.mpr ⟨e, he, rfl⟩

private theorem dhpsiStage1_unified_support_spec (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (idx n : ℕ) (d : F.Desc)
    {choice : DHPSIChoice} {hKeep : List (List Bool × List Bool)} {st₁ : List DHPSIROEntry}
    (hm : ((choice, hKeep), st₁) ∈ (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
      (dhpsiSpecStage1 F spec n d) []).support) :
    dhpsiEntryIdxInv idx st₁ ∧ dhpsiFullScalarInv F d st₁ ∧
      (∀ q ∈ spec.keepQueries choice, q ∈ st₁.map DHPSIROEntry.query) ∧
      hKeep = (spec.keepQueries choice).map fun q =>
        (q, ((dhpsiEraseEntries st₁).lookup ((), q)).getD []) := by
  obtain ⟨hi₁, hs₁, -⟩ := runWith_dhpsiUnifiedOracle_inv F d idx _ []
    (dhpsiEntryIdxInv_nil idx) (fun _ h => by cases h) hm
  have hro : ((choice, hKeep), dhpsiEraseEntries st₁) ∈
      (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiSpecStage1 F spec n d) []).support := by
    have hmap := runWith_dhpsiUnifiedOracle_to_ro F d idx (dhpsiSpecStage1 F spec n d) []
    rw [show dhpsiEraseEntries [] = [] from rfl] at hmap
    rw [← hmap]; exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_, hm, rfl⟩
  simp only [dhpsiSpecStage1, runWith_norm] at hro
  supp_cases hro with ⟨p₀, hm₀, p₁, hm₁, ⟨rfl, rfl⟩, heq⟩
  have hro₀ := (dhpsiROInv_runWith F d (spec.env.choose n d) (dhpsiROInv_nil F d) hm₀).1
  obtain ⟨hro₁, _, hfst, hpairs⟩ := dhpsiQueryHashes_support_spec F d (spec.keepQueries p₀.1)
    hro₀ hm₁
  rw [spec.hkeep_canon] at hfst
  refine ⟨hi₁, hs₁, mem_map_query_of_erase_pairs hfst fun p hp => heq ▸ hpairs p hp, ?_⟩
  rw [dhpsiQueryHashes_pairs_eq F d (spec.keepQueries p₀.1) hro₁
    (by rw [spec.hkeep_canon]; exact hfst) hpairs, spec.hkeep_canon, ← heq]
  refine List.map_congr_left fun q hq => ?_
  rcases List.mem_map.mp (hfst ▸ hq) with ⟨p, hp, rfl⟩
  have hlookup : (dhpsiEraseEntries st₁).lookup ((), p.1) = some p.2 :=
    heq ▸ (List.lookup_eq_some_iff_mem hro₁.1).mpr (hpairs p hp)
  have henc := dhpsiCacheFunc_encode F d hro₁ (hpairs p hp)
  rw [← heq] at henc; simp [hlookup, henc]

private theorem dhpsiStage2_unified_support_spec (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (idx : ℕ) (d : F.Desc)
    (choice : DHPSIChoice) {st₁ st₂ : List DHPSIROEntry} {ps : List (List Bool × List Bool)}
    (hi₁ : dhpsiEntryIdxInv idx st₁) (hs₁ : dhpsiFullScalarInv F d st₁)
    (hm : (ps, st₂) ∈ (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).support) :
    dhpsiEntryIdxInv idx st₂ ∧ dhpsiFullScalarInv F d st₂ ∧
      (∀ e ∈ st₁, e ∈ st₂) ∧ (∀ y ∈ spec.randQueries choice, y ∈ st₂.map DHPSIROEntry.query) := by
  obtain ⟨hi₂, hs₂, hsub⟩ := runWith_dhpsiUnifiedOracle_inv F d idx _ st₁ hi₁ hs₁ hm
  have hro : (ps, dhpsiEraseEntries st₂) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice))
        (dhpsiEraseEntries st₁)).support := by
    rw [← runWith_dhpsiUnifiedOracle_to_ro F d idx _ st₁]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(ps, st₂), hm, rfl⟩
  have hro₁ : dhpsiROInv F d (dhpsiEraseEntries st₁) := ⟨by
    simpa [dhpsiEraseEntries, List.map_map, Function.comp_def] using
      hi₁.1.map (f := fun q : List Bool => ((), q)) (fun _ _ h => by cases h; rfl),
    fun p hp => by
      rcases List.mem_map.mp hp with ⟨e, he, rfl⟩; exact ⟨(e.scalar : ZMod (F.order d)), hs₁ e he⟩⟩
  obtain ⟨_, _, hfst, hpairs⟩ := dhpsiQueryHashes_support_spec F d (spec.randQueries choice)
    hro₁ hro
  rw [spec.hrand_canon] at hfst
  exact ⟨hi₂, hs₂, hsub, mem_map_query_of_erase_pairs hfst hpairs⟩

private theorem dhpsiBuildKeepEntries_eq_hybridKeep (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (a : ZMod (F.order d)) (localExp : ℕ) (xs : List (List Bool))
    {st : List DHPSIROEntry} (hs : dhpsiFullScalarInv F d st)
    (hmem : ∀ q ∈ xs, q ∈ st.map DHPSIROEntry.query)
    {hKeep : List (List Bool × List Bool)}
    (hk : hKeep = xs.map fun q => (q, ((dhpsiEraseEntries st).lookup ((), q)).getD [])) :
    dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp xs st =
      dhpsiHybridKeepEntries F d a localExp hKeep := by
  rw [dhpsiHybridKeepEntries, hk, List.map_map]
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨i, hi, hfind, _⟩ := dhpsiEntryIdxInv_find?_query_getElem (hmem q hq)
  have he := hs st[i] (List.getElem_mem hi)
  have h1 : dhpsiBlindWord F d st[i].scalar (F.encode d (a • F.generator d)) =
      dhpsiBlindWord F d a.val st[i].elemWord := by
    rw [he, dhpsiBlindWord_encode, dhpsiBlindWord_encode, smul_smul, smul_smul,
      ZMod.natCast_zmod_val, mul_comm]
  have h2 : dhpsiBlindWord F d (localExp * st[i].scalar) (F.encode d (a • F.generator d)) =
      dhpsiBlindWord F d (localExp * a.val) st[i].elemWord := by
    rw [he, dhpsiBlindWord_encode, dhpsiBlindWord_encode, smul_smul, smul_smul]
    push_cast; rw [ZMod.natCast_zmod_val, mul_right_comm]
  simp [hfind, h1, h2]

private theorem dhpsiUnifiedRandWord_eq_hybrid_of_not_isAt (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (isReal : Bool) (a cRand : ZMod (F.order d)) {idx : ℕ} {st : List DHPSIROEntry}
    (hi : dhpsiEntryIdxInv idx st) (hs : dhpsiFullScalarInv F d st)
    {y : List Bool} (hy : y ∈ st.map DHPSIROEntry.query) (ha : (dhpsiEntryD st y).isAt = false) :
    dhpsiUnifiedRandWord F d isReal a cRand st y =
      dhpsiHybridRandWord F d a (dhpsiEraseEntries st) idx y := by
  obtain ⟨i, hi_lt, hfind, hq_eq⟩ := dhpsiEntryIdxInv_find?_query_getElem hy
  have hrank := hq_eq ▸ dhpsiQueryRank_eraseEntries_getElem hi hi_lt
  have he := hs st[i] (List.getElem_mem hi_lt)
  have hai : st[i].isAt = false := by simpa [dhpsiEntryD, hfind] using ha
  dsimp only [dhpsiUnifiedRandWord, dhpsiEntryRandWord, dhpsiEntryD, dhpsiHybridRandWord]
  simp only [hfind, lookup_dhpsiEraseEntries, Option.map_some, hrank, Option.getD_some,
    Option.isSome_some, ↓reduceIte]
  by_cases hlt : st.length - 1 - i < idx
  · simp [(hi.2 i hi_lt).2, hlt, he, dhpsiBlindWord_encode, smul_smul, mul_comm]
  · simp [(hi.2 i hi_lt).2, hlt, hai]

private theorem dhpsiUnifiedRandWord_true_eq_hybridRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (a cRand : ZMod (F.order d)) {idx : ℕ} {st : List DHPSIROEntry}
    (hi : dhpsiEntryIdxInv idx st) (hs : dhpsiFullScalarInv F d st)
    {y : List Bool} (hy : y ∈ st.map DHPSIROEntry.query) :
    dhpsiUnifiedRandWord F d true a cRand st y =
      dhpsiHybridRandWord F d a (dhpsiEraseEntries st) (idx + 1) y := by
  obtain ⟨i, hi_lt, hfind, hq_eq⟩ := dhpsiEntryIdxInv_find?_query_getElem hy
  have hrank := hq_eq ▸ dhpsiQueryRank_eraseEntries_getElem hi hi_lt
  have he := hs st[i] (List.getElem_mem hi_lt)
  cases hat : (dhpsiEntryD st y).isAt
  · have hne : st.length - 1 - i ≠ idx := by
      have hai : st[i].isAt = false := by simpa [dhpsiEntryD, hfind] using hat
      simpa [(hi.2 i hi_lt).1] using hai
    rw [dhpsiUnifiedRandWord_eq_hybrid_of_not_isAt F d true a cRand hi hs hy hat]
    simp [dhpsiHybridRandWord, hrank, show (st.length - 1 - i < idx) ↔
      (st.length - 1 - i < idx + 1) by omega]
  · have hai : st[i].isAt = true := by simpa [dhpsiEntryD, hfind] using hat
    have heq : st.length - 1 - i = idx := of_decide_eq_true ((hi.2 i hi_lt).1.symm.trans hai)
    simp [dhpsiUnifiedRandWord, dhpsiEntryRandWord, dhpsiEntryD, dhpsiHybridRandWord, hfind,
      lookup_dhpsiEraseEntries, hrank, (hi.2 i hi_lt).2, hai, heq, he, dhpsiBlindWord_encode,
      mul_smul]

private theorem dhpsiUnifiedRandWord_false_eq_hybridRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (a : ZMod (F.order d)) {idx : ℕ} {st : List DHPSIROEntry}
    (hi : dhpsiEntryIdxInv idx st) (hs : dhpsiFullScalarInv F d st)
    {ys : List (List Bool)} (hnodup : ys.Nodup) (hmem : ∀ y ∈ ys, y ∈ st.map DHPSIROEntry.query) :
    (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun cRand =>
        ys.mapM (dhpsiUnifiedRandWord F d false a cRand st)) =
      ys.mapM (dhpsiHybridRandWord F d a (dhpsiEraseEntries st) idx) := by
  let sp : List Bool → Bool := fun y => (dhpsiEntryD st y).isAt
  have hcount : ys.countP sp ≤ 1 :=
    countP_le_one_of_nodup_unique sp hnodup fun y₁ hy₁ y₂ hy₂ hs₁ hs₂ => by
      obtain ⟨i₁, hi₁, hf₁, hq₁⟩ := dhpsiEntryIdxInv_find?_query_getElem (hmem y₁ hy₁)
      obtain ⟨i₂, hi₂, hf₂, hq₂⟩ := dhpsiEntryIdxInv_find?_query_getElem (hmem y₂ hy₂)
      simp only [sp, dhpsiEntryD, hf₁, hf₂, Option.getD_some] at hs₁ hs₂
      rw [← hq₁, ← hq₂, dhpsiEntryIdxInv_isAt_unique hi (List.getElem_mem hi₁)
        (List.getElem_mem hi₂) hs₁ hs₂]
  let target y := if y ∈ st.map DHPSIROEntry.query then
    dhpsiHybridRandWord F d a (dhpsiEraseEntries st) idx y else dhpsiUniformElem F d
  refine (bind_mapM_single_special (PMF.uniformOfFintype (ZMod (F.order d))) sp
      (fun cRand y => dhpsiUnifiedRandWord F d false a cRand st y) target
      (fun s => F.encode d (s • F.generator d)) (fun y hy_sp _ => ?_) (fun y hy_sp => ?_)
      ys hcount).trans (mapM_pmf_congr fun y hy => by dsimp only [target]; simp [hmem y hy])
  · by_cases hy : y ∈ st.map DHPSIROEntry.query
    · simp only [target, hy, ↓reduceIte]
      exact dhpsiUnifiedRandWord_eq_hybrid_of_not_isAt F d false a _ hi hs hy hy_sp
    · have hfn : dhpsiFindEntry st y = none := List.find?_eq_none.mpr fun e he hq =>
        hy (List.mem_map.mpr ⟨e, he, beq_iff_eq.mp hq⟩)
      simp only [dhpsiUnifiedRandWord, dhpsiEntryRandWord, target, hfn, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, hy]
  · have hy : y ∈ st.map DHPSIROEntry.query := by_contra fun hy_n => by
      have hf : dhpsiFindEntry st y = none := List.find?_eq_none.mpr fun e he hq =>
        hy_n (List.mem_map.mpr ⟨e, he, beq_iff_eq.mp hq⟩)
      simp [sp, dhpsiEntryD, hf] at hy_sp
    obtain ⟨i, hi_lt, hfind, hq_eq⟩ := dhpsiEntryIdxInv_find?_query_getElem hy
    have hrank := hq_eq ▸ dhpsiQueryRank_eraseEntries_getElem hi hi_lt
    have ha : st[i].isAt = true := by simpa [sp, dhpsiEntryD, hfind] using hy_sp
    have hb' : st[i].isBefore = false := Bool.eq_false_iff.mpr fun h => by
      have := dhpsiEntryIdxInv_isBefore_not_isAt hi (List.getElem_mem hi_lt) h
      rw [ha] at this; cases this
    have heq_idx : st.length - 1 - i = idx := of_decide_eq_true ((hi.2 i hi_lt).1.symm.trans ha)
    exact ⟨fun _ => by simp [dhpsiUnifiedRandWord, dhpsiEntryRandWord, dhpsiEntryD, hfind, hb', ha],
      by dsimp only [target]; simp [hy, dhpsiHybridRandWord, hrank, heq_idx]⟩

private theorem dhpsiHybridRandWord_idx_eq_succ_of_hasAtInKeep (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (d : F.Desc) (a : ZMod (F.order d))
    {idx : ℕ} (choice : DHPSIChoice) {st₁ st₂ : List DHPSIROEntry}
    (hi₂ : dhpsiEntryIdxInv idx st₂) (hsub : ∀ e ∈ st₁, e ∈ st₂)
    (hkeep : dhpsiHasAtInKeep (spec.keepQueries choice) st₁ = true)
    (hmem_keep : ∀ q ∈ spec.keepQueries choice, q ∈ st₁.map DHPSIROEntry.query)
    (hmem_rand : ∀ y ∈ spec.randQueries choice, y ∈ st₂.map DHPSIROEntry.query)
    {y : List Bool} (hy : y ∈ spec.randQueries choice) :
    dhpsiHybridRandWord F d a (dhpsiEraseEntries st₂) (idx + 1) y =
      dhpsiHybridRandWord F d a (dhpsiEraseEntries st₂) idx y := by
  unfold dhpsiHasAtInKeep at hkeep
  rcases List.any_eq_true.mp hkeep with ⟨q, hq_mem, hq_at⟩
  obtain ⟨i₀, hi₀, hf₀, hq₀⟩ := dhpsiEntryIdxInv_find?_query_getElem (hmem_keep q hq_mem)
  have heq₀ : (st₁[i₀]).isAt = true := by simpa [dhpsiEntryD, hf₀] using hq_at
  obtain ⟨i₁, hi₁, h_eq₁⟩ := List.mem_iff_getElem.mp (hsub st₁[i₀] (List.getElem_mem hi₀))
  have hpos₀ : st₂.length - 1 - i₁ = idx :=
    of_decide_eq_true ((hi₂.2 i₁ hi₁).1.symm.trans (h_eq₁ ▸ heq₀))
  obtain ⟨j, hj, _, hqj⟩ := dhpsiEntryIdxInv_find?_query_getElem (hmem_rand y hy)
  have hrank := hqj ▸ dhpsiQueryRank_eraseEntries_getElem hi₂ hj
  have hneq_ji : j ≠ i₁ := fun h => by
    subst h; exact spec.hdisjoint choice q hq_mem (by rw [← hq₀, ← h_eq₁, hqj]; exact hy)
  have hneq_rank : dhpsiQueryRank (dhpsiEraseEntries st₂) y ≠ idx := by rw [hrank]; omega
  dsimp only [dhpsiHybridRandWord]
  simp [show (dhpsiQueryRank (dhpsiEraseEntries st₂) y < idx + 1) ↔
    (dhpsiQueryRank (dhpsiEraseEntries st₂) y < idx) by omega]

private theorem dhpsiHybridGame_eq_unified (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (limit idx n : ℕ) (d : F.Desc) :
    dhpsiHybridGame F spec limit n d = (do
      let a ← PMF.uniformOfFintype (ZMod (F.order d))
      let ((choice, hKeep), st₁) ←
        ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (dhpsiSpecStage1 F spec n d) []
      let localExp ← ProbComp.eval (F.sampleNonzeroExp n d)
      dhpsiSpecStage23 F spec (dhpsiUnifiedOracle F d idx)
        (fun st₂ => dhpsiHybridRandWord F d a (dhpsiEraseEntries st₂) limit)
        (dhpsiHybridKeepEntries F d a localExp hKeep) n d choice localExp st₁) := by
  dsimp only [dhpsiHybridGame, dhpsiSpecStage23, Bind.bind, Pure.pure]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  have h1 := runWith_dhpsiUnifiedOracle_to_ro F d idx (dhpsiSpecStage1 F spec n d) []
  rw [show dhpsiEraseEntries [] = [] from rfl] at h1
  rw [← h1, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨choice, hKeep⟩, st₁⟩ =>
    congrArg (PMF.bind _) (funext fun localExp => ?_))
  rw [← runWith_dhpsiUnifiedOracle_to_ro F d idx _ st₁, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨_, st₂⟩ =>
    congrArg (PMF.bind _) (funext fun randWords => ?_))
  rw [← runWith_dhpsiUnifiedOracle_to_ro F d idx _ st₂]
  simp [pmf_norm, Function.comp_def]

private theorem sub_apply_true_toReal_bind {α : Type} (p : PMF α) (f₁ f₂ : α → Game) :
    ((p.bind f₁) true).toReal - ((p.bind f₂) true).toReal =
      ∑' x, (p x).toReal * ((f₁ x true).toReal - (f₂ x true).toReal) := by
  have hsum : ∀ f : α → Game, Summable fun x => (p x).toReal * (f x true).toReal := fun f =>
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (by
        simpa only [ENNReal.toReal_one] using
          ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)))
      (Probability.PMF.summable_toReal p)
  rw [Probability.PMF.bind_apply_toReal_tsum, Probability.PMF.bind_apply_toReal_tsum,
    ← (hsum f₁).tsum_sub (hsum f₂)]
  exact tsum_congr fun _ => by ring

private theorem sub_apply_true_toReal_bind_congr {α : Type} (p : PMF α) (f₁ f₂ g₁ g₂ : α → Game)
    (h : ∀ x ∈ p.support,
      (f₁ x true).toReal - (f₂ x true).toReal = (g₁ x true).toReal - (g₂ x true).toReal) :
    ((p.bind f₁) true).toReal - ((p.bind f₂) true).toReal =
      ((p.bind g₁) true).toReal - ((p.bind g₂) true).toReal := by
  rw [sub_apply_true_toReal_bind, sub_apply_true_toReal_bind]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · simp [show p x = 0 by simpa [PMF.mem_support_iff] using hx]

private theorem dhpsiSpecUnifiedGame_diff_eq_hybrid (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (idx n : ℕ) (d : F.Desc) :
    ((dhpsiSpecUnifiedGame F spec true idx n d true).toReal -
        (dhpsiSpecUnifiedGame F spec false idx n d true).toReal) =
      ((dhpsiHybridGame F spec (idx + 1) n d true).toReal -
        (dhpsiHybridGame F spec idx n d true).toReal) := by
  have hcRand : ∀ isReal, dhpsiSpecUnifiedGame F spec isReal idx n d =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (dhpsiSpecStage1 F spec n d) []).bind
          fun ((choice, _), st₁) => (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun localExp =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun cRand =>
              if dhpsiHasAtInKeep (spec.keepQueries choice) st₁ then PMF.pure false
              else dhpsiSpecStage23 F spec (dhpsiUnifiedOracle F d idx)
                (dhpsiUnifiedRandWord F d isReal a cRand)
                (dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp
                  (spec.keepQueries choice) st₁) n d choice localExp st₁ := fun isReal => by
    dsimp only [dhpsiSpecUnifiedGame, dhpsiSpecChronGame, Bind.bind, Pure.pure]; pmf_swap
  rw [hcRand true, hcRand false, dhpsiHybridGame_eq_unified F spec (idx + 1) idx n d,
    dhpsiHybridGame_eq_unified F spec idx idx n d]
  dsimp only [Bind.bind, Pure.pure]
  refine sub_apply_true_toReal_bind_congr _ _ _ _ _ fun a _ =>
    sub_apply_true_toReal_bind_congr _ _ _ _ _ fun ⟨⟨choice, hKeep⟩, st₁⟩ hm₁ =>
      sub_apply_true_toReal_bind_congr _ _ _ _ _ fun localExp _ => ?_
  obtain ⟨hi₁, hs₁, hmem_k, hkeep_eq⟩ := dhpsiStage1_unified_support_spec F spec idx n d hm₁
  let stgH (lim : ℕ) := dhpsiSpecStage23 F spec (dhpsiUnifiedOracle F d idx)
    (fun st₂ => dhpsiHybridRandWord F d a (dhpsiEraseEntries st₂) lim)
    (dhpsiHybridKeepEntries F d a localExp hKeep) n d choice localExp st₁
  by_cases hkeep : dhpsiHasAtInKeep (spec.keepQueries choice) st₁
  · simp only [hkeep, ↓reduceIte, PMF.bind_const, sub_self]
    have heq : stgH (idx + 1) = stgH idx :=
      Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, st₂⟩ hm₂ => by
        obtain ⟨hi₂, _, hsub, hmem_r⟩ :=
          dhpsiStage2_unified_support_spec F spec idx d choice hi₁ hs₁ hm₂
        exact congrArg (PMF.bind · _) (mapM_pmf_congr fun y hy =>
          dhpsiHybridRandWord_idx_eq_succ_of_hasAtInKeep F spec d a choice hi₂ hsub hkeep
            hmem_k hmem_r hy)
    change (0 : ℝ) = (stgH (idx + 1) true).toReal - (stgH idx true).toReal
    rw [heq, sub_self]
  · simp only [hkeep, Bool.false_eq_true, ↓reduceIte]
    have hkt := dhpsiBuildKeepEntries_eq_hybridKeep F d a localExp (spec.keepQueries choice)
      hs₁ hmem_k hkeep_eq
    have hSide : ∀ b : Bool, ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun cRand =>
        dhpsiSpecStage23 F spec (dhpsiUnifiedOracle F d idx)
          (dhpsiUnifiedRandWord F d b a cRand)
          (dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp
            (spec.keepQueries choice) st₁) n d choice localExp st₁) =
        stgH (if b then idx + 1 else idx) := fun b => by
      rw [hkt]; dsimp only [stgH, dhpsiSpecStage23, Bind.bind]; rw [PMF.bind_comm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, st₂⟩ hm₂ => ?_
      obtain ⟨hi₂, hs₂, _, hmem_r⟩ :=
        dhpsiStage2_unified_support_spec F spec idx d choice hi₁ hs₁ hm₂
      cases b
      · rw [← PMF.bind_bind]
        exact congrArg (PMF.bind · _) (dhpsiUnifiedRandWord_false_eq_hybridRandWord F d a hi₂ hs₂
          (spec.hrand_nodup choice) hmem_r)
      · exact (congrArg (PMF.bind _) (funext fun cRand => congrArg (PMF.bind · _)
          (mapM_pmf_congr fun y hy =>
            dhpsiUnifiedRandWord_true_eq_hybridRandWord F d a cRand hi₂ hs₂
              (hmem_r y hy)))).trans (PMF.bind_const _ _)
    rw [hSide true, hSide false]; rfl

private theorem advantage_setup_hybrid_le (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (setup : ℕ → PMF F.Desc) (M n : ℕ) [NeZero M] :
    Game.advantage ((setup n).bind (dhpsiHybridGame F spec M n))
        ((setup n).bind (dhpsiHybridGame F spec 0 n)) =
      (M : ℝ≥0) * Game.advantage
        ((setup n).bind fun d => (PMF.uniformOfFintype (Fin M)).bind fun i =>
          dhpsiSpecIdxExact F spec true i.val n d)
        ((setup n).bind fun d => (PMF.uniformOfFintype (Fin M)).bind fun i =>
          dhpsiSpecIdxExact F spec false i.val n d) := by
  have htel : ∀ d, ((dhpsiHybridGame F spec M n d true).toReal -
      (dhpsiHybridGame F spec 0 n d true).toReal) =
      (M : ℝ) * ((((PMF.uniformOfFintype (Fin M)).bind fun i =>
        dhpsiSpecIdxExact F spec true i.val n d) true).toReal -
        (((PMF.uniformOfFintype (Fin M)).bind fun i =>
          dhpsiSpecIdxExact F spec false i.val n d) true).toReal) := fun d => by
    have hred := Game.succProbability_hybrid_reduction
      (fun k => dhpsiHybridGame F spec k n d)
      (fun k => dhpsiSpecIdxExact F spec false k n d)
      (fun k => dhpsiSpecIdxExact F spec true k n d) M M le_rfl 1 fun i _ => by
        simp only [Game.coe_succProbability, one_mul,
          ← dhpsiSpecUnifiedGame_eq_dhpsiSpecIdxExact]
        linarith [dhpsiSpecUnifiedGame_diff_eq_hybrid F spec i n d]
    simp only [Fin.is_lt, ↓reduceIte, mul_one, Game.coe_succProbability] at hred
    linarith
  apply NNReal.eq
  rw [Game.coe_advantage, NNReal.coe_mul, Game.coe_advantage, NNReal.coe_natCast,
    ← abs_of_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M), ← abs_mul]
  congr 1
  change (((setup n).bind (dhpsiHybridGame F spec M n) true).toReal -
      ((setup n).bind (dhpsiHybridGame F spec 0 n) true).toReal) =
    (M : ℝ) * ((((setup n).bind fun d => (PMF.uniformOfFintype (Fin M)).bind fun i =>
        dhpsiSpecIdxExact F spec true i.val n d) true).toReal -
      (((setup n).bind fun d => (PMF.uniformOfFintype (Fin M)).bind fun i =>
        dhpsiSpecIdxExact F spec false i.val n d) true).toReal)
  rw [sub_apply_true_toReal_bind, sub_apply_true_toReal_bind, ← tsum_mul_left]
  exact tsum_congr fun d => by rw [← mul_assoc, mul_comm (M : ℝ), mul_assoc, htel d]

/-! ### Top and bottom endpoint characterizations -/

/-- When `L` bounds the Stage-2 cache length on every supported run, `dhpsiHybridGame` at threshold
`L` blinds every `randQueries` element using its cached random-oracle image. -/
theorem dhpsiHybridGame_top_eq (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (L n : ℕ) (d : F.Desc)
    (hL : DHPSIStage2CacheBounded F spec n d L) :
    dhpsiHybridGame F spec L n d = (do
      let a ← PMF.uniformOfFintype (ZMod (F.order d))
      let ((choice, hKeep), st₁) ←
        ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiSpecStage1 F spec n d) []
      let localExp ← ProbComp.eval (F.sampleNonzeroExp n d)
      let (_, st₂) ← ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁
      let randWords := (spec.randQueries choice).map fun y =>
        dhpsiBlindWord F d a.val ((st₂.lookup ((), y)).getD [])
      let keepEntries := dhpsiHybridKeepEntries F d a localExp hKeep
      let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
      PMF.map Prod.fst (ProbOracleComp.runWith (dhpsiROOracle F d) (spec.env.guess gIn) st₂)) := by
  dsimp only [dhpsiHybridGame, dhpsiSpecStage23, Bind.bind, Pure.pure]
  peel_binds a st1 localExp st2
  rcases st1 with ⟨⟨choice, hKeep⟩, st₁⟩; rcases st2 with ⟨ps, st₂⟩
  have hro₀ := (dhpsiROInv_runWith F d (dhpsiSpecStage1 F spec n d) (dhpsiROInv_nil F d) st1_mem).1
  obtain ⟨_, _, hfst, hpairs⟩ := dhpsiQueryHashes_support_spec F d (spec.randQueries choice)
    hro₀ st2_mem
  rw [spec.hrand_canon] at hfst
  have hlen := hL choice hKeep st₁ st1_mem ps st₂ st2_mem
  have hmap : (spec.randQueries choice).mapM (dhpsiHybridRandWord F d a st₂ L) =
      PMF.pure ((spec.randQueries choice).map fun y =>
        dhpsiBlindWord F d a.val ((st₂.lookup ((), y)).getD [])) := by
    refine (mapM_pmf_congr fun y hy => ?_).trans List.mapM_pure
    rcases List.mem_map.mp (hfst ▸ hy) with ⟨p, hp, rfl⟩
    have hlt : dhpsiQueryRank st₂ p.1 < L := by
      unfold dhpsiQueryRank
      exact (List.findIdx_lt_length.mpr ⟨(((), p.1), p.2), List.mem_reverse.mpr (hpairs p hp),
        by simp⟩).trans_le (by simpa using hlen)
    simp [dhpsiHybridRandWord, hlt]
  rw [hmap, PMF.pure_bind]

/-- At threshold `0`, `dhpsiHybridGame` discards the Stage-2 `randQueries` calls and samples
`|randQueries|` independent uniform encoded group elements. -/
theorem dhpsiHybridGame_bot_eq (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) :
    dhpsiHybridGame F spec 0 n d = (do
      let a ← PMF.uniformOfFintype (ZMod (F.order d))
      let ((choice, hKeep), st₁) ←
        ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiSpecStage1 F spec n d) []
      let localExp ← ProbComp.eval (F.sampleNonzeroExp n d)
      let randWords ← (PMF.iid ((PMF.uniformOfFintype (ZMod (F.order d))).map
        fun s => F.encode d (s • F.generator d)) (spec.randQueries choice).length).map
          List.ofFn
      let keepEntries := dhpsiHybridKeepEntries F d a localExp hKeep
      let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
      PMF.map Prod.fst (ProbOracleComp.runWith (dhpsiROOracle F d) (spec.env.guess gIn) st₁)) := by
  dsimp only [dhpsiHybridGame, dhpsiSpecStage23, Bind.bind, Pure.pure]
  peel_binds a st1 localExp
  rcases st1 with ⟨⟨choice, hKeep⟩, st₁⟩
  have hmap : ∀ st₂, (spec.randQueries choice).mapM (dhpsiHybridRandWord F d a st₂ 0) =
      (PMF.iid (dhpsiUniformElem F d) (spec.randQueries choice).length).map List.ofFn :=
    fun st₂ => by
    rw [show dhpsiHybridRandWord F d a st₂ 0 = fun _ => dhpsiUniformElem F d from funext fun _ => by
      simp [dhpsiHybridRandWord], list_mapM_const_eq_iid]
  simp_rw [hmap]; rw [PMF.bind_comm]
  exact congrArg (PMF.bind _) (funext fun _ => Cslib.RandomOracle.runWith_memoize_discard_prog _
    (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) _ st₁)

/-! ### Statistical closeness of `dhpsiSpecToDDH` and polynomial resource bounds -/

private def DHPSIGuessQueryBounded (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d) (idx : ℕ)
    (choice : DHPSIChoice) (localExp : ℕ) (st₁ : List DHPSIROEntry) (q_g : ℕ) : Prop :=
  ∀ st₂ ∈ (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).support,
    ∀ randWords ∈ ((spec.randQueries choice).mapM
      (dhpsiExactRandWord F d u w st₂.2)).support,
    (spec.env.guess (spec.buildGuessInput ⟨n, d, choice, localExp,
      dhpsiBuildKeepEntries F d (F.encode d u) localExp (spec.keepQueries choice) st₁,
      randWords⟩)).IsQueryBounded q_g

private theorem advantage_bind_sampleModIndex_fin_le (n M : ℕ) [NeZero M] (k : ℕ → Game) :
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleModIndex (n + (encNat M).length) M)).bind k)
      ((PMF.uniformOfFintype (Fin M)).bind fun i => k i.val) ≤ 1 / 2 ^ n := by
  rw [ProbComp.sampleModIndex_eq_sampleModNat _ (NeZero.pos M)]
  have hcast : ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat M).length) M)).map
      (Nat.cast : ℕ → ZMod M)).bind (fun x : ZMod M => k x.val) =
      (ProbComp.eval (ProbComp.sampleModNat (n + (encNat M).length) M)).bind k := by
    rw [ProbComp.eval_sampleModNat, PMF.map_comp, PMF.bind_map, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun _ => by simp [Function.comp_def, ZMod.val_natCast])
  let e : ZMod M ≃ Fin M :=
    { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      invFun := fun x => x.val
      left_inv := ZMod.natCast_zmod_val
      right_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt) }
  have hu : (PMF.uniformOfFintype (ZMod M)).bind (fun x : ZMod M => k x.val) =
      (PMF.uniformOfFintype (Fin M)).bind fun i => k i.val := by
    change (PMF.uniformOfFintype (ZMod M)).bind ((fun i : Fin M => k i.val) ∘ e) = _
    rw [← PMF.bind_map, Probability.PMF.uniformOfFintype_map_equiv e]
  have hord_le : (M : ℝ) ≤ 2 ^ (encNat M).length := by
    exact_mod_cast (by
      simpa only [encNat_apply, ← Nat.size_eq_bits_len] using (Nat.lt_size_self M).le)
  have hdist : dist ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat M).length) M)).map
      (Nat.cast : ℕ → ZMod M)) (PMF.uniformOfFintype (ZMod M)) ≤ 1 / 2 ^ n :=
    (ProbComp.dist_map_natCast_eval_sampleModNat_le _ _).trans <|
      (show (M : ℝ) / 2 ^ (n + (encNat M).length) = ((M : ℝ) / 2 ^ (encNat M).length) / 2 ^ n by
        rw [pow_add]; ring) ▸ div_le_div_of_nonneg_right
        ((div_le_one (by positivity)).mpr hord_le) (by positivity)
  rw [← NNReal.coe_le_coe, Game.advantage_eq_nnDist, coe_nnDist, ← hcast, ← hu]
  exact (PMF.dist_bind_le _ _ _).trans (hdist.trans_eq (by simp))

private theorem advantage_bind_dhpsiExactRandWord_le (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (u w : F.Carrier d) (st : List DHPSIROEntry)
    (y : List Bool) (k : List Bool → Game) :
    Game.advantage
      ((ProbComp.eval (dhpsiBuildRandWord F n d (F.encode d u) (F.encode d w) st y)).bind k)
      ((dhpsiExactRandWord F d u w st y).bind k) ≤ 1 / 2 ^ n := by
  dsimp only [dhpsiBuildRandWord, dhpsiExactRandWord, dhpsiEntryRandWord]
  have hrand : Game.advantage
      ((ProbComp.eval ((fun r => dhpsiBlindWord F d r (F.encode d (F.generator d))) <$>
        F.sampleExp n d)).bind k) ((dhpsiUniformElem F d).bind k) ≤ 1 / 2 ^ n := by
    simpa only [ProbComp.eval_map, PMF.bind_map, Function.comp_def, dhpsiBlindWord_encode,
      ZMod.natCast_mod] using F.advantage_bind_sampleExp_le n d fun t =>
      k (F.encode d (t • F.generator d))
  split_ifs
  · simp [ProbComp.eval_pure, PMF.pure_bind, dhpsiBlindWord_encode]
  · simp [ProbComp.eval_pure, PMF.pure_bind]
  · exact hrand
  · exact hrand

private theorem advantage_bind_dhpsiExactRandWords_le (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (u w : F.Carrier d) (st : List DHPSIROEntry)
    (ys : List (List Bool)) (k : List (List Bool) → Game) :
    Game.advantage
      ((ProbComp.eval (ys.mapM (dhpsiBuildRandWord F n d (F.encode d u) (F.encode d w) st))).bind k)
      ((ys.mapM (dhpsiExactRandWord F d u w st)).bind k) ≤ (ys.length : ℝ≥0) / 2 ^ n := by
  induction ys generalizing k with
  | nil => simp [PMF.pure_bind]
  | cons y ys ih =>
    simp only [List.mapM_cons, List.length_cons]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    simp only [Bind.bind, Pure.pure, PMF.bind_bind, PMF.pure_bind]
    let mid : Game := (ProbComp.eval (dhpsiBuildRandWord F n d (F.encode d u) (F.encode d w)
      st y)).bind fun a => (ys.mapM (dhpsiExactRandWord F d u w st)).bind fun as => k (a :: as)
    have hA : Game.advantage _ mid ≤ (ys.length : ℝ≥0) / 2 ^ n :=
      Game.advantage_bind_le_nnreal _ _ _ fun a => ih fun as => k (a :: as)
    have hB : Game.advantage mid _ ≤ 1 / 2 ^ n :=
      advantage_bind_dhpsiExactRandWord_le F n d u w st y fun a =>
        (ys.mapM (dhpsiExactRandWord F d u w st)).bind fun as => k (a :: as)
    exact ((Game.advantage_triangle _ mid _).trans (add_le_add hA hB)).trans_eq
      (by rw [← add_div, Nat.cast_add_one])

private theorem runWith_dhpsiExactOracle_pptInv (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) {α : Type} (p : FunctionOracleComp Unit α)
    (st : List DHPSIROEntry) (hi : dhpsiPPTOracleInv F caller st = true)
    {r : α} {st' : List DHPSIROEntry}
    (hm : (r, st') ∈ (ProbOracleComp.runWith
      (dhpsiExactOracle F caller.groupParameters caller.vWord caller.idx) p st).support) :
    dhpsiPPTOracleInv F caller st' = true :=
  ProbOracleComp.runWith_invariant
    (dhpsiExactOracle F caller.groupParameters caller.vWord caller.idx)
    (fun s => dhpsiPPTOracleInv F caller s = true)
    (fun req s hs _ _ hres => by
      rw [dhpsiPPTOracleInv_iff] at hs ⊢; simp only [dhpsiExactOracle] at hres
      by_cases hf : (dhpsiFindEntry s req.2).isSome
      · simp only [hf, ↓reduceIte] at hres; supp_cases hres; exact hs
      · by_cases hat : s.length = caller.idx
        · simp only [hf, Bool.false_eq_true, ↓reduceIte, hat, decide_true] at hres; supp_cases hres
          exact fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ Nat.le_max_left _ _) (hs e)
        · simp only [hf, Bool.false_eq_true, ↓reduceIte, hat, decide_false] at hres
          supp_cases hres with ⟨_, rfl, rfl⟩
          exact fun e he => (List.mem_cons.mp he).elim
            (fun h => h ▸ (length_encode_le_dhpsiHashLen F _ _).trans (le_max_right _ _)) (hs e))
    p st hi r st' hm

private theorem mem_support_runWith_dhpsiSpecStage1 {F : DecodablePrimeOrderGroupFamily}
    {V : Type} {spec : DHPSIHybridSpec F V} {State : Type}
    (o : Unit × List Bool → StateT State PMF (List Bool)) {n : ℕ} {d : F.Desc}
    (s : State) {choice : DHPSIChoice} {hKeep : List (List Bool × List Bool)} {s₁ : State}
    (hm : ((choice, hKeep), s₁) ∈
      (ProbOracleComp.runWith o (dhpsiSpecStage1 F spec n d) s).support) :
    ∃ s₀, (choice, s₀) ∈ (ProbOracleComp.runWith o (spec.env.choose n d) s).support := by
  simp only [dhpsiSpecStage1, runWith_norm] at hm
  supp_cases hm with ⟨⟨ch, s₀⟩, hm₀, _, _, ⟨rfl, -⟩, -⟩
  exact ⟨s₀, hm₀⟩

private def DHPSIStage1Bounds (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) (q1 q_c q_g : ℕ) : Prop :=
  (dhpsiSpecStage1 F spec n d).IsQueryBounded q1 ∧
  (∀ {State : Type} (o : Unit × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (ch : DHPSIChoice),
    (ch, s') ∈ (ProbOracleComp.runWith o (spec.env.choose n d) s).support →
      (spec.randQueries ch).length ≤ q_c) ∧
  (∀ (u v w : F.Carrier d) (idx : ℕ) (ch : DHPSIChoice) (hK : List (List Bool × List Bool))
      (st₁ : List DHPSIROEntry),
    ((ch, hK), st₁) ∈ (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
      (dhpsiSpecStage1 F spec n d) []).support →
    ∀ localExp ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support,
      DHPSIGuessQueryBounded F spec n d u v w idx ch localExp st₁ q_g)

private theorem dhpsiSpecAfterStage1_advantage_le (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d)
    (idx : ℕ) (choice : DHPSIChoice) (localExp : ℕ) (st₁ : List DHPSIROEntry)
    {q_c q_g : ℕ} (hi₁ : dhpsiPPTOracleInv F ⟨n, d, F.encode d v, idx⟩ st₁ = true)
    (hrc : (spec.randQueries choice).length ≤ q_c)
    (hg_bound : DHPSIGuessQueryBounded F spec n d u v w idx choice localExp st₁ q_g) :
    Game.advantage
      (ProbComp.eval (dhpsiSpecAfterStage1 F spec
        ⟨n, d, F.encode d u, F.encode d v, F.encode d w, idx, choice, localExp, st₁⟩))
      (if dhpsiHasAtInKeep (spec.keepQueries choice) st₁ then PMF.pure false
        else dhpsiSpecStage23 F spec (dhpsiExactOracle F d (F.encode d v) idx)
          (dhpsiExactRandWord F d u w)
          (dhpsiBuildKeepEntries F d (F.encode d u) localExp (spec.keepQueries choice) st₁)
          n d choice localExp st₁) ≤ (q_c + q_c + q_g : ℝ≥0) / 2 ^ n := by
  dsimp only [dhpsiSpecAfterStage1, dhpsiSpecStage23]
  by_cases hkeep : dhpsiHasAtInKeep (spec.keepQueries choice) st₁
  · simp [hkeep]
  · simp only [hkeep, Bool.false_eq_true, ↓reduceIte, dhpsiGuardSt_of_inv F _ _ hi₁,
      ProbComp.eval_bind, ProbComp.eval_pure]
    let caller : DHPSIROCaller F.Desc := ⟨n, d, F.encode d v, idx⟩
    let keepEntries := dhpsiBuildKeepEntries F d (F.encode d u) localExp
      (spec.keepQueries choice) st₁
    let K_mid1 (res : List (List Bool × List Bool) × List DHPSIROEntry) :=
      (ProbComp.eval ((spec.randQueries choice).mapM
        (dhpsiBuildRandWord F n d (F.encode d u) (F.encode d w) res.2))).bind fun randWords =>
          (ProbComp.eval (((spec.env.guess (spec.buildGuessInput
            ⟨n, d, choice, localExp, keepEntries, randWords⟩)).runState
              (dhpsiPPTOracle F caller)).run (dhpsiGuardSt F caller res.2))).bind
            fun a => PMF.pure a.1
    let K_mid2 (st₂ : List DHPSIROEntry) :=
      ((spec.randQueries choice).mapM (dhpsiExactRandWord F d u w st₂)).bind fun randWords =>
        (ProbComp.eval (((spec.env.guess (spec.buildGuessInput
          ⟨n, d, choice, localExp, keepEntries, randWords⟩)).runState
            (dhpsiPPTOracle F caller)).run (dhpsiGuardSt F caller st₂))).bind
          fun a => PMF.pure a.1
    let G1 := (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind K_mid1
    let G2 := (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind
        fun res => K_mid2 res.2
    have h1 : Game.advantage
        ((ProbComp.eval (((dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)).runState
          (dhpsiPPTOracle F caller)).run st₁)).bind K_mid1) G1 ≤ (q_c : ℝ≥0) / 2 ^ n :=
      (advantage_runState_dhpsiPPTOracle_le F n d (F.encode d v) idx _
        (spec.hrand_canon choice ▸ dhpsiQueryHashes_isQueryBounded _ _) st₁ K_mid1).trans
        (by gcongr)
    have h2 : Game.advantage G1 G2 ≤ (q_c : ℝ≥0) / 2 ^ n :=
      Game.advantage_bind_le_nnreal _ _ _ fun ⟨_, st₂⟩ =>
        (advantage_bind_dhpsiExactRandWords_le F n d u w st₂ _ _).trans (by gcongr)
    have h3 : Game.advantage G2
        ((ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
          (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind fun res =>
          ((spec.randQueries choice).mapM (dhpsiExactRandWord F d u w res.2)).bind fun randWords =>
            (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
              (spec.env.guess (spec.buildGuessInput
                ⟨n, d, choice, localExp, keepEntries, randWords⟩)) res.2).map Prod.fst) ≤
        (q_g : ℝ≥0) / 2 ^ n :=
      Game.advantage_bind_le_of_support _ _ _ fun ⟨ps, st₂⟩ hm₂ =>
        Game.advantage_bind_le_of_support _ _ _ fun randWords hrw => by
          have hi₂ := runWith_dhpsiExactOracle_pptInv F caller _ st₁ hi₁ hm₂
          simp only [dhpsiGuardSt_of_inv F _ _ hi₂, ← PMF.bind_pure_comp]
          exact advantage_runState_dhpsiPPTOracle_le F n d (F.encode d v) idx _
            (hg_bound (ps, st₂) hm₂ randWords hrw) st₂ fun res => PMF.pure res.1
    game_trans G1, G2 using [h1, h2, h3]

private theorem dhpsiSpecToDDH_triple_advantage_le (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (Q : ℕ → ℕ) (n : ℕ) [NeZero (Q n)] (d : F.Desc)
    (u v w : F.Carrier d) {q1 q_c q_g : ℕ} (hb : DHPSIStage1Bounds F spec n d q1 q_c q_g) :
    Game.advantage (ProbComp.eval (dhpsiSpecToDDH F spec Q n d u v w))
        ((PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
          dhpsiSpecIdxTripleGame F spec n d u v w i.val) ≤
      (1 + q1 + q_c + q_c + q_g : ℝ≥0) / 2 ^ n := by
  dsimp only [dhpsiSpecToDDH]; rw [ProbComp.eval_bind]
  let runAt (idx : ℕ) : Game := ProbComp.eval do
    let caller : DHPSIROCaller F.Desc := ⟨n, d, F.encode d v, idx⟩
    let ((choice, _), st₁) ←
      ((dhpsiSpecStage1 F spec n d).runState (dhpsiPPTOracle F caller)).run []
    let localExp ← F.sampleNonzeroExp n d
    dhpsiSpecAfterStage1 F spec
      ⟨n, d, F.encode d u, F.encode d v, F.encode d w, idx, choice, localExp, st₁⟩
  have hidx := advantage_bind_sampleModIndex_fin_le n (Q n) runAt
  have hfin : Game.advantage ((PMF.uniformOfFintype (Fin (Q n))).bind fun i => runAt i.val)
      ((PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
        dhpsiSpecIdxTripleGame F spec n d u v w i.val) ≤ (q1 + q_c + q_c + q_g : ℝ≥0) / 2 ^ n := by
    refine Game.advantage_bind_le_nnreal _ _ _ fun i => ?_
    dsimp only [runAt]; simp only [ProbComp.eval_bind]
    let kAfter (res : (DHPSIChoice × List (List Bool × List Bool)) × List DHPSIROEntry) : Game :=
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun localExp =>
        ProbComp.eval (dhpsiSpecAfterStage1 F spec ⟨n, d, F.encode d u, F.encode d v,
          F.encode d w, i.val, res.1.1, localExp, res.2⟩)
    let Gmid := (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) i.val)
      (dhpsiSpecStage1 F spec n d) []).bind kAfter
    have hs1 := advantage_runState_dhpsiPPTOracle_le F n d (F.encode d v) i.val
      (dhpsiSpecStage1 F spec n d) hb.1 [] kAfter
    have hafter : Game.advantage Gmid (dhpsiSpecIdxTripleGame F spec n d u v w i.val) ≤
        (q_c + q_c + q_g : ℝ≥0) / 2 ^ n := by
      dsimp only [Gmid, kAfter, dhpsiSpecIdxTripleGame, dhpsiSpecChronGame, Bind.bind]
      peel_binds res localExp; rcases res with ⟨⟨choice, hK⟩, st₁⟩
      obtain ⟨s₀, hm₀⟩ := mem_support_runWith_dhpsiSpecStage1 _ [] res_mem
      exact dhpsiSpecAfterStage1_advantage_le F spec n d u v w i.val choice localExp st₁
        (runWith_dhpsiExactOracle_pptInv F ⟨n, d, F.encode d v, i.val⟩ _ [] rfl res_mem)
        (hb.2.1 _ [] s₀ choice hm₀)
        (hb.2.2 u v w i.val choice hK st₁ res_mem localExp localExp_mem)
    game_trans Gmid using [hs1, hafter]
  game_trans (PMF.uniformOfFintype (Fin (Q n))).bind (fun i => runAt i.val) using [hidx, hfin]

private theorem length_dhpsiBuildKeepEntries_le (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (uWord : List Bool) (localExp : ℕ)
    (xs : List (List Bool)) (st : List DHPSIROEntry) (M : ℕ)
    (hi : dhpsiPPTOracleInv F caller st = true)
    (hv : caller.vWord.length ≤ dhpsiHashLen F caller.groupParameters)
    (hxs : xs.length ≤ M) (hxlen : ∀ q ∈ xs, q.length ≤ M) :
    (encDHPSIKeepEntries (dhpsiBuildKeepEntries F caller.groupParameters uWord localExp xs
      st)).length ≤ M * (2 * (2 * M + 2 + 2 * (2 * dhpsiHashLen F caller.groupParameters + 2) +
        (2 * dhpsiHashLen F caller.groupParameters + 2) + 4) + 2) := by
  unfold encDHPSIKeepEntries
  let E := 2 * M + 2 + 2 * (2 * dhpsiHashLen F caller.groupParameters + 2) +
    (2 * dhpsiHashLen F caller.groupParameters + 2) + 4
  refine (length_encList_le _ _ (b := E) fun p hp => ?_).trans
    ((Nat.mul_le_mul_right (2 * E + 1) (by simp [dhpsiBuildKeepEntries, hxs])).trans
      (Nat.mul_le_mul_left M (by omega)))
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  have hq_le : q.length ≤ M := hxlen q hq
  let e := (dhpsiFindEntry st q).getD ⟨false, false, q, [], 0⟩
  have hew : e.elemWord.length ≤ dhpsiHashLen F caller.groupParameters := by
    dsimp only [e]
    rcases hf : dhpsiFindEntry st q with _ | e₀
    · simp
    · simp only [Option.getD_some]
      exact ((dhpsiPPTOracleInv_iff F caller st).mp hi e₀ (List.mem_of_find?_eq_some hf)).trans
        (max_le hv le_rfl)
  have hb1 := length_dhpsiBlindWord_le F caller.groupParameters e.scalar uWord
  have hb2 := length_dhpsiBlindWord_le F caller.groupParameters (localExp * e.scalar) uWord
  dsimp only [E, e] at hew hb1 hb2 ⊢; enc_len

private theorem length_mem_dhpsiExactRandWords_le (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (u w : F.Carrier d) (st : List DHPSIROEntry)
    (ys rws : List (List Bool)) (hm : rws ∈ (ys.mapM (dhpsiExactRandWord F d u w st)).support) :
    rws.length = ys.length ∧ ∀ x ∈ rws, x.length ≤ dhpsiHashLen F d := by
  have h1 : ∀ y r, r ∈ (dhpsiExactRandWord F d u w st y).support →
      r.length ≤ dhpsiHashLen F d := fun y r hr => by
    dsimp only [dhpsiExactRandWord, dhpsiEntryRandWord] at hr
    split_ifs at hr <;> supp_cases hr <;> exact length_encode_le_dhpsiHashLen F d _
  induction ys generalizing rws with
  | nil => simp only [List.mapM_nil, Pure.pure] at hm; supp_cases hm; simp
  | cons y ys ih =>
    simp only [List.mapM_cons, Bind.bind, Pure.pure] at hm
    supp_cases hm with ⟨a, ha, rws', hrws', rfl⟩
    obtain ⟨hlen, hall⟩ := ih rws' hrws'
    exact ⟨by simp [hlen], fun x hx =>
      (List.mem_cons.mp hx).elim (fun h => h ▸ h1 y a ha) (hall x)⟩

private theorem computableInPolyTime_dhpsiPoly (c₁ k₁ c₂ k₂ c_d k_d : ℕ) :
    ComputableInPolyTime (fun n => c₁ * (2 * n + 2 + c_d * (n + 1) ^ k_d + 1) ^ k₁ +
      c₂ * (2 * n + 2 + c_d * (n + 1) ^ k_d + 1) ^ k₂ + 1) encUnary encUnary := by
  polytime

private theorem poly_mono {c k x y : ℕ} (h : x ≤ y) : c * (x + 1) ^ k ≤ c * (y + 1) ^ k :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _)

private theorem dhpsiSpec_guess_queryBound (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) {setup : ℕ → PMF F.Desc}
    {c_d k_d : ℕ} (hd_bound : ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d)
    {L_c : ℕ → ℕ} (hLc_poly : PolynomiallyBounded L_c)
    (hc_bound : ∀ n, ∀ d ∈ (setup n).support, ∀ {State : Type}
      (o : Unit × List Bool → StateT State PMF (List Bool)) (s s' : State) (choice : DHPSIChoice),
      (choice, s') ∈ (ProbOracleComp.runWith o (spec.env.choose n d) s).support →
        (encDHPSIChoice choice).length ≤ L_c n) :
    ∃ q_g : ℕ → ℕ, PolynomiallyBounded q_g ∧
      ∀ n, ∀ d ∈ (setup n).support, ∀ (u v w : F.Carrier d) (idx : ℕ)
        (choice : DHPSIChoice) (hK : List (List Bool × List Bool)) (st₁ : List DHPSIROEntry),
        ((choice, hK), st₁) ∈ (ProbOracleComp.runWith
          (dhpsiExactOracle F d (F.encode d v) idx) (dhpsiSpecStage1 F spec n d) []).support →
        ∀ localExp ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support,
        DHPSIGuessQueryBounded F spec n d u v w idx choice localExp st₁ (q_g n) := by
  obtain ⟨c_k, k_k, hlen_k⟩ := spec.hkeep_poly.isPPTOn.length_le
  obtain ⟨c_l, k_l, hlen_l⟩ :=
    (F.isPPTOn_sampleNonzeroExp (ComputableInPolyTime.fst encUnary F.encDesc)
      (ComputableInPolyTime.snd encUnary F.encDesc)).length_le
  obtain ⟨c_b, k_b, hlen_b⟩ := spec.hbuild_poly.isPPTOn.length_le
  obtain ⟨c_g, k_g, hqg⟩ := spec.henv.2.query_bounds
  let D_max (n : ℕ) := c_d * (n + 1) ^ k_d
  let L_in (n : ℕ) := 2 * n + 2 + D_max n
  let L_k (n : ℕ) := L_c n + c_k * (L_c n + 1) ^ k_k
  let H_max (n : ℕ) := F.exists_length_encode_le.choose *
    (D_max n + 1) ^ F.exists_length_encode_le.choose_spec.choose
  let B_max (n : ℕ) := 64 * (n + D_max n + L_c n + c_l * (L_in n + 1) ^ k_l +
    L_k n * (2 * (2 * L_k n + 2 + 2 * (2 * H_max n + 2) + (2 * H_max n + 2) + 4) + 2) +
    L_c n * (2 * H_max n + 1) + 1)
  let q_g (n : ℕ) := c_g * (c_b * (B_max n + 1) ^ k_b + 1) ^ k_g
  refine ⟨q_g, by dsimp [q_g, B_max, H_max, L_k, L_in, D_max]; fun_prop,
    fun n d hd u v w idx ch hK st₁ hm₁ localExp hloc st₂ _ randWords hrw => ?_⟩
  have hdl := hd_bound n d hd
  have hLin : (encDHPSISetupInput F.encDesc (n, d)).length ≤ L_in n := by
    dsimp [encDHPSISetupInput, L_in, D_max]; enc_len
  obtain ⟨s₀, hm₀⟩ := mem_support_runWith_dhpsiSpecStage1 _ [] hm₁
  have hch := hc_bound n d hd _ [] s₀ ch hm₀
  have hhl : dhpsiHashLen F d ≤ H_max n := poly_mono hdl
  obtain ⟨hrw_len, hrw_all⟩ := length_mem_dhpsiExactRandWords_le F d u w st₂.2 _ randWords hrw
  have hkeep_len : (encList encBits (spec.keepQueries ch)).length ≤ L_k n :=
    (hlen_k ch _ (by simp [ProbComp.eval_pure])).trans ((poly_mono hch).trans (Nat.le_add_left _ _))
  have hk_ent : (encDHPSIKeepEntries (dhpsiBuildKeepEntries F d (F.encode d u) localExp
      (spec.keepQueries ch) st₁)).length ≤
      L_k n * (2 * (2 * L_k n + 2 + 2 * (2 * H_max n + 2) + (2 * H_max n + 2) + 4) + 2) :=
    (length_dhpsiBuildKeepEntries_le F ⟨n, d, F.encode d v, idx⟩ (F.encode d u)
      localExp (spec.keepQueries ch) st₁ (L_k n)
      (runWith_dhpsiExactOracle_pptInv F ⟨n, d, F.encode d v, idx⟩ _ [] rfl hm₁)
      (length_encode_le_dhpsiHashLen F d v)
      (((spec.hkeep_len ch).trans hch).trans (Nat.le_add_right _ _))
      (fun q hq => (SizedListEncoding.length_elem_le (encA := encBits) _ q hq).trans
        hkeep_len)).trans (Nat.mul_le_mul_left _ (by dsimp only; omega))
  have hloc_le := (hlen_l (n, d) localExp hloc).trans (poly_mono hLin)
  have hrw_le := (length_encList_le encBits randWords fun x hx =>
    (hrw_all x hx).trans hhl).trans
    (Nat.mul_le_mul_right _ (hrw_len.symm ▸ (spec.hrand_len ch).trans hch))
  let bin : DHPSIBuildInput F.Desc := ⟨n, d, ch, localExp,
    dhpsiBuildKeepEntries F d (F.encode d u) localExp (spec.keepQueries ch) st₁, randWords⟩
  have hbuild_in : (encDHPSIBuildInput F.Desc F.encDesc bin).length ≤ B_max n := by
    rw [encDHPSIBuildInput_apply]; dsimp only [bin, B_max, D_max, L_k, L_in, H_max] at *; enc_len
  have hg_in := (hlen_b bin (spec.buildGuessInput bin) (by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff])).trans (poly_mono hbuild_in)
  exact (hqg (spec.buildGuessInput bin)).1.mono (poly_mono hg_in)

private theorem dhpsiSpec_poly_bounds (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) {setup : ℕ → PMF F.Desc}
    (hdesc : ∃ c_d k_d : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d) :
    ∃ Q q1 q_c q_g : ℕ → ℕ,
      (∀ n, 1 ≤ Q n) ∧ ComputableInPolyTime Q encUnary encUnary ∧
      PolynomiallyBounded Q ∧ PolynomiallyBounded q1 ∧
      PolynomiallyBounded q_c ∧ PolynomiallyBounded q_g ∧
      (∀ n, ∀ d ∈ (setup n).support,
        DHPSIStage1Bounds F spec n d (q1 n) (q_c n) (q_g n) ∧
        DHPSIStage2CacheBounded F spec n d (Q n)) := by
  obtain ⟨c_d, k_d, hd_bound⟩ := hdesc
  obtain ⟨c₁, k₁, hqb1⟩ := (isOraclePPTOn_dhpsiSpecStage1 F spec).query_bounds
  obtain ⟨c_c, k_c, hlen_c⟩ := Probability.IsOraclePPTOn.length_le spec.henv.1
  let L_in (n : ℕ) := 2 * n + 2 + c_d * (n + 1) ^ k_d
  let q1 (n : ℕ) := c₁ * (L_in n + 1) ^ k₁
  let L_c (n : ℕ) := c_c * (L_in n + 1) ^ k_c
  let Q (n : ℕ) := q1 n + L_c n + 1
  have hLin_le : ∀ n, ∀ d ∈ (setup n).support,
      (encDHPSISetupInput F.encDesc (n, d)).length ≤ L_in n := fun n d hd => by
    have := hd_bound n d hd; dsimp [encDHPSISetupInput, L_in]; enc_len
  have hq1_bound : ∀ n, ∀ d ∈ (setup n).support,
      (dhpsiSpecStage1 F spec n d).IsQueryBounded (q1 n) := fun n d hd =>
    (hqb1 (n, d)).1.mono (poly_mono (hLin_le n d hd))
  have hc_bound : ∀ n, ∀ d ∈ (setup n).support, ∀ {State : Type}
      (o : Unit × List Bool → StateT State PMF (List Bool)) (s s' : State) (choice : DHPSIChoice),
      (choice, s') ∈ (ProbOracleComp.runWith o (spec.env.choose n d) s).support →
        (encDHPSIChoice choice).length ≤ L_c n := fun n d hd _ o s s' ch hm =>
    (hlen_c (n, d) _ o s s' ch hm).trans (poly_mono (hLin_le n d hd))
  have hLc_poly : PolynomiallyBounded L_c := by dsimp [L_c, L_in]; fun_prop
  obtain ⟨q_g, hqg_poly, hqg_bound⟩ :=
    dhpsiSpec_guess_queryBound F spec hd_bound hLc_poly hc_bound
  refine ⟨Q, q1, L_c, q_g, fun n => by dsimp [Q]; omega,
    computableInPolyTime_dhpsiPoly c₁ k₁ c_c k_c c_d k_d,
    by dsimp [Q, q1, L_c, L_in]; fun_prop, by dsimp [q1, L_in]; fun_prop, hLc_poly, hqg_poly,
    fun n d hd => ⟨⟨hq1_bound n d hd,
      fun o s s' ch hm => (spec.hrand_len ch).trans (hc_bound n d hd o s s' ch hm),
      hqg_bound n d hd⟩, fun ch _ st₁ hm₁ _ st₂ hm₂ => ?_⟩⟩
  have h1 := (memoize_cache_bounds_prob _ _ (fun _ => 0) (q1 n) 0 (hq1_bound n d hd)
    (OracleComp.QueriesSatisfy.of_forall (by rintro (_ | _) <;> simp) _) [] st₁ _ hm₁).1
  have h2 := (memoize_cache_bounds_prob _ _ (fun _ => 0) _ 0
    (spec.hrand_canon ch ▸ dhpsiQueryHashes_isQueryBounded (dhpsiHashLen F d)
      (spec.randQueries ch))
    (OracleComp.QueriesSatisfy.of_forall (by rintro (_ | _) <;> simp) _) st₁ st₂ _ hm₂).1
  obtain ⟨s₀, hm₀⟩ := mem_support_runWith_dhpsiSpecStage1 _ [] hm₁
  have h3 := (spec.hrand_len ch).trans (hc_bound n d hd _ [] s₀ ch hm₀)
  change st₁.length ≤ 0 + q1 n at h1; dsimp [Q]; omega

private theorem advantage_ddhGame_dhpsiSpecToDDH_le (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (setup : ℕ → PMF F.Desc) (Q q1 q_c q_g : ℕ → ℕ)
    (isReal : Bool) (n : ℕ) [NeZero (Q n)]
    (hb : ∀ d ∈ (setup n).support, DHPSIStage1Bounds F spec n d (q1 n) (q_c n) (q_g n)) :
    Game.advantage
      (if isReal then F.toPrimeOrderGroupFamily.ddhRealGame setup (dhpsiSpecToDDH F spec Q) n
        else F.toPrimeOrderGroupFamily.ddhRandomGame setup (dhpsiSpecToDDH F spec Q) n)
      ((setup n).bind fun d => (PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
        dhpsiSpecIdxExact F spec isReal i.val n d) ≤
      (1 + q1 n + q_c n + q_c n + q_g n : ℝ≥0) / 2 ^ n := by
  have hcomm : ∀ d, ((PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
        dhpsiSpecIdxExact F spec isReal i.val n d) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (if isReal then PMF.pure (a * b) else PMF.uniformOfFintype (ZMod (F.order d))).bind
            fun c => (PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
              dhpsiSpecIdxTripleGame F spec n d (a • F.generator d) (b • F.generator d)
                (c • F.generator d) i.val := fun d => by
    cases isReal <;> simp only [dhpsiSpecIdxExact, Bool.false_eq_true, ↓reduceIte, Bind.bind] <;>
      pmf_swap
  cases isReal
  · simp only [Bool.false_eq_true, ↓reduceIte, PrimeOrderGroupFamily.ddhRandomGame_eq,
      Game.withSetup, ddhRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
    peel_binds d; rw [hcomm d]; simp only [Bool.false_eq_true, ↓reduceIte]
    peel_binds a b c
    exact dhpsiSpecToDDH_triple_advantage_le F spec Q n d _ _ _ (hb d d_mem)
  · simp only [↓reduceIte, PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup, ddhRealExperiment,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    peel_binds d; rw [hcomm d]; simp only [↓reduceIte, PMF.pure_bind]
    peel_binds a b
    exact dhpsiSpecToDDH_triple_advantage_le F spec Q n d _ _ _ (hb d d_mem)

/-- Under `DDH` with polynomially bounded group descriptions, the distinguishing advantage between
the top (`Q n`) and bottom (`0`) chronological hybrid games is negligible, and both the Stage-2
cache length and `|randQueries|` admit polynomial upper bounds. -/
theorem negligible_advantage_dhpsiHybrid_of_DDH (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (setup : ℕ → PMF F.Desc)
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c_d k_d : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d)
    (spec : DHPSIHybridSpec F V) :
    ∃ Q q_c : ℕ → ℕ, (∀ n, 1 ≤ Q n) ∧ PolynomiallyBounded Q ∧ PolynomiallyBounded q_c ∧
      (∀ n, ∀ d ∈ (setup n).support, DHPSIStage2CacheBounded F spec n d (Q n)) ∧
      (∀ n, ∀ d ∈ (setup n).support, ∀ choice s,
        (choice, s) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
          (spec.env.choose n d) []).support → (spec.randQueries choice).length ≤ q_c n) ∧
      Negligible fun n => Game.advantage ((setup n).bind (dhpsiHybridGame F spec (Q n) n))
        ((setup n).bind (dhpsiHybridGame F spec 0 n)) := by
  obtain ⟨Q, q1, q_c, q_g, hQ_pos, hQ_comp, hQ_poly, hq1_poly, hqc_poly, hqg_poly, hb⟩ :=
    dhpsiSpec_poly_bounds F spec hdesc
  refine ⟨Q, q_c, hQ_pos, hQ_poly, hqc_poly, fun n d hd => (hb n d hd).2,
    fun n d hd ch s hm => (hb n d hd).1.2.1 _ [] s ch hm, ?_⟩
  have hddh := hDDH (dhpsiSpecToDDH F spec Q) (isPPT_dhpsiSpecToDDH F spec hQ_comp)
  have hle : ∀ n, Game.advantage ((setup n).bind (dhpsiHybridGame F spec (Q n) n))
      ((setup n).bind (dhpsiHybridGame F spec 0 n)) ≤
      (Q n : ℝ≥0) * (Game.advantage (F.toPrimeOrderGroupFamily.ddhRealGame setup
        (dhpsiSpecToDDH F spec Q) n) (F.toPrimeOrderGroupFamily.ddhRandomGame setup
          (dhpsiSpecToDDH F spec Q) n) +
        (2 * (1 + q1 n + q_c n + q_c n + q_g n : ℝ≥0) / 2 ^ n)) := fun n => by
    have : NeZero (Q n) := ⟨by have := hQ_pos n; omega⟩
    rw [advantage_setup_hybrid_le]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ℝ≥0) ≤ _)
    have hR := advantage_ddhGame_dhpsiSpecToDDH_le F spec setup Q q1 q_c q_g true n
      fun d hd => (hb n d hd).1
    have hF := advantage_ddhGame_dhpsiSpecToDDH_le F spec setup Q q1 q_c q_g false n
      fun d hd => (hb n d hd).1
    simp only [↓reduceIte, Bool.false_eq_true] at hR hF
    game_trans F.toPrimeOrderGroupFamily.ddhRealGame setup (dhpsiSpecToDDH F spec Q) n,
      F.toPrimeOrderGroupFamily.ddhRandomGame setup (dhpsiSpecToDDH F spec Q) n using [hR, _, hF]
    · exact le_rfl
    · ring_nf; exact le_rfl
  negligible using hle

end Cslib.Crypto.Protocols.DHPSI
