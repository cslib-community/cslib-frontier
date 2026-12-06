/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.ChaumBlindRSA.Scheme
public import CslibFrontier.Crypto.Computational.RSAUnitInversion
public import CslibFrontier.Foundations.Control.Monad.Memoize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT

/-!
# One-more unforgeability of FDH Chaum blind RSA in the random oracle model

This module formalizes asymptotic one-more unforgeability (`OMUFSecure`) of Full-Domain-Hash
Chaum blind RSA over `(ZMod N)ˣ` in the random oracle model, and proves that it follows from a
uniform strict oracle-PPT chosen-target one-more RSA inversion assumption (`OMRSAHard`),
following the Bellare–Namprempre–Pointcheval–Semanko (2003) / `[PointchevalStern2000]` reduction.

* **Chosen-target one-more RSA (`OMRSAHard`):** an oracle-PPT adversary `B` receiving `(1ⁿ, pk)`
  with access to a uniform unit target oracle `(ZMod N)ˣ` (channel `false`) and an RSA inversion
  oracle `(· ^ d mod N)` (channel `true`) outputs `k` distinct-index `(targetIndex, root)` claims
  verifying under `pk` after making strictly fewer than `k` inversion queries.
* **Chaum blind RSA one-more unforgeability (`OMUFSecure`):** an oracle-PPT adversary `A` receiving
  `(1ⁿ, pk)` with access to a blind-signing oracle (channel `false`) and a full-domain random
  oracle `H : List Bool → (ZMod N)ˣ` (channel `true`) outputs `k` distinct-message `Claim`s
  verifying against `H` after making strictly fewer than `k` blind-signing queries.
* **Certified uniform reduction (`omufToOMRSA`):** `omufToOMRSA A` simulates `H` on cache misses
  using `OMRSA`'s target oracle, forwards blind-signing queries to `OMRSA`'s inversion oracle,
  lazily resolves any unqueried claim messages, and maps each claim to its chronological target
  index. It carries a direct `IsOraclePPT` certificate (`isOraclePPT_omufToOMRSA`) and exact
  zero-loss reduction bound (`succProbability_omufGame_le`).

## Main definitions

* `Cslib.Crypto.ChaumBlindRSA.OMRSAClaim`, `Cslib.Crypto.ChaumBlindRSA.encOMRSAClaim`:
  target-index/root claim and its canonical binary encoding.
* `Cslib.Crypto.ChaumBlindRSA.OMRSAAdversary`, `Cslib.Crypto.ChaumBlindRSA.omrsaGame`,
  `Cslib.Crypto.ChaumBlindRSA.OMRSAHard`: one-more RSA adversary, game, and assumption.
* `Cslib.Crypto.ChaumBlindRSA.OMUFAdversary`, `Cslib.Crypto.ChaumBlindRSA.omufGame`,
  `Cslib.Crypto.ChaumBlindRSA.OMUFSecure`: FDH-ROM one-more unforgeability adversary, game, and
  security predicate.
* `Cslib.Crypto.ChaumBlindRSA.omufToOMRSA`: certified uniform strict oracle-PPT reduction.

## Main results

* `Cslib.Crypto.ChaumBlindRSA.isOraclePPT_omufToOMRSA`: `omufToOMRSA A` is strict oracle-PPT
  whenever `A` is.
* `Cslib.Crypto.ChaumBlindRSA.succProbability_omufGame_le`: per-parameter bound
  `Pr[omufGame gen A n] ≤ Pr[omrsaGame gen (omufToOMRSA A) n]`.
* `Cslib.Crypto.ChaumBlindRSA.OMRSAHard.omufSecure`: `OMRSAHard gen → OMUFSecure gen`.
-/

@[expose] public section

namespace Cslib.Crypto.ChaumBlindRSA

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- A claim `(targetIndex, root)` output in the one-more RSA inversion game, pairing a
chronological `0`-based index into the issued target log with a candidate `e`-th root modulo `N`.
-/
structure OMRSAClaim where
  /-- Chronological `0`-based index of the challenged target in the issued target log. -/
  targetIndex : ℕ
  /-- Candidate `e`-th root modulo `N`. -/
  root : ℕ
  deriving DecidableEq, Repr

/-- Canonical binary encoding of an `OMRSAClaim`. -/
enc_structure encOMRSAClaim : OMRSAClaim where
  targetIndex : encNat, root : encNat

/-- Adaptive word-level adversary for the chosen-target one-more RSA inversion game: channel
`false` requests a fresh uniform unit target modulo `N`; channel `true` queries `(· ^ d mod N)`. -/
abbrev OMRSAAdversary := ℕ → List Bool → WordOracleComp Bool (List OMRSAClaim)

/-- Adaptive word-level adversary for Chaum blind RSA one-more unforgeability in the FDH random
oracle model: channel `false` queries the blind-signing oracle; channel `true` queries the random
oracle `H : List Bool → (ZMod N)ˣ`. -/
abbrev OMUFAdversary := ℕ → List Bool → WordOracleComp Bool (List Claim)

/-- Uniform unit residue sampler modulo `desc.modulus` in `[0, N)`. -/
noncomputable def sampleUnitResidue (desc : RSADesc) : PMF ℕ :=
  (fun u : (ZMod desc.modulus)ˣ => (desc.unitResidue u : ℕ)) <$>
    PMF.uniformOfFintype (ZMod desc.modulus)ˣ

theorem mem_support_sampleUnitResidue {desc : RSADesc} {y : ℕ}
    (hy : y ∈ (sampleUnitResidue desc).support) :
    y < desc.modulus ∧ Nat.Coprime y desc.modulus := by
  change y ∈ (PMF.map _ _).support at hy
  simp only [PMF.support_map, Set.mem_image] at hy
  obtain ⟨u, -, rfl⟩ := hy
  exact ⟨(desc.unitResidue u).isLt, ZMod.val_coe_unit_coprime u⟩

/-- Deterministic word-level RSA inversion answer: if `arg` is the canonical `encNat` word of a
unit residue `z < desc.modulus`, returns `encNat (rsaInvert desc.modulus desc.d z)`, else `[]`. -/
def signWordAnswer (desc : RSADesc) (arg : List Bool) : List Bool :=
  let z := Decoder.nat.decode arg
  if arg == encNat z && z < desc.modulus && Nat.Coprime z desc.modulus then
    encNat (rsaInvert desc.modulus desc.d z)
  else []

theorem length_signWordAnswer_le (desc : RSADesc) (arg : List Bool) :
    (signWordAnswer desc arg).length ≤ (encRSAPublicKey desc.publicKey).length := by
  unfold signWordAnswer
  dsimp only
  split_ifs with h
  · exact length_encNat_le_encRSAPublicKey desc.publicKey (Nat.mod_lt _ desc.modulus_pos)
  · simp

/-! ### Chosen-target one-more RSA inversion (`OMRSAHard`) -/

/-- Stateful PMF oracle for `omrsaExperiment`: channel `false` appends a fresh uniform unit target
to the chronological target log (`List ℕ`); channel `true` increments the inversion counter and
returns `signWordAnswer desc arg`. -/
noncomputable def omrsaOracle (desc : RSADesc) :
    Bool × List Bool → StateT (List ℕ × ℕ) PMF (List Bool)
  | (false, _) => fun st => do
      let y ← sampleUnitResidue desc
      PMF.pure (encNat y, (st.1 ++ [y], st.2))
  | (true, arg) => fun st =>
      PMF.pure (signWordAnswer desc arg, (st.1, st.2 + 1))

/-- Winning condition for the chosen-target one-more RSA game: all claimed `targetIndex` values are
pairwise distinct, strictly more claims are output than inversion queries made, and every claim
verifies under `pk` against the corresponding target challenge. -/
def omrsaAccept (pk : RSAPublicKey) (targets : List ℕ) (invCount : ℕ)
    (claims : List OMRSAClaim) : Bool :=
  decide ((claims.map OMRSAClaim.targetIndex).Nodup ∧ invCount < claims.length) &&
    claims.all fun c =>
      match targets[c.targetIndex]? with
      | some y => verify pk y c.root
      | none => false

/-- Single-instance chosen-target one-more RSA inversion experiment for `desc : RSADesc`. -/
noncomputable def omrsaExperiment (desc : RSADesc) (B : OMRSAAdversary) (n : ℕ) : Game := do
  let (claims, targets, invCount) ←
    ProbOracleComp.runWith (omrsaOracle desc) (B n (encRSAPublicKey desc.publicKey)) ([], 0)
  PMF.pure (omrsaAccept desc.publicKey targets invCount claims)

/-- Asymptotic chosen-target one-more RSA inversion game for RSA key generator `gen`. -/
noncomputable def omrsaGame (gen : RSAGen) (B : OMRSAAdversary) (n : ℕ) : Game :=
  (gen n).bind fun desc => omrsaExperiment desc B n

/-- **Uniform chosen-target one-more RSA inversion assumption (`OMRSAHard`)**, novel to this
library: for RSA key generator `gen`, every uniform strict oracle-PPT adversary `B` querying a
fresh uniform unit target oracle (`false`) and an RSA inversion oracle `(· ^ d mod N)` (`true`)
outputs strictly more verified `(targetIndex, root)` pairs with distinct target indices than
inversion queries made with only negligible probability.

Compared to standard `[BonehShoup2023]` `RSAUnitOneWay` (§10.6.2, p. 416), `OMRSAHard` grants
both adaptive target generation and adaptive inversion queries, formalizing the uniform strict
oracle-PPT counterpart of the Bellare–Namprempre–Pointcheval–Semanko (2003) RSA-CTI /
`[PointchevalStern2000]` one-more model. -/
def OMRSAHard (gen : RSAGen) : Prop :=
  ∀ B : OMRSAAdversary, IsOraclePPT (encList encOMRSAClaim) B →
    Negligible fun n => Game.succProbability (omrsaGame gen B n)

/-! ### FDH-ROM Chaum blind RSA one-more unforgeability (`OMUFSecure`) -/

/-- Stateful PMF oracle for `omufExperiment`: channel `false` increments the blind-signing counter
and returns `signWordAnswer desc arg`; channel `true` lazily samples a uniform unit digest in
`(ZMod N)ˣ` per distinct message word in `cache` and returns `encNat y`. -/
noncomputable def omufOracle (desc : RSADesc) :
    Bool × List Bool → StateT (List (List Bool × ℕ) × ℕ) PMF (List Bool)
  | (false, arg) => fun st =>
      PMF.pure (signWordAnswer desc arg, (st.1, st.2 + 1))
  | (true, msg) => fun st => do
      let res ← memoize (fun _ => sampleUnitResidue desc) msg st.1
      PMF.pure (encNat res.1, (res.2, st.2))

/-- Lazily evaluate the random oracle along `claims`, returning `true` iff every `(c.message,
c.signature)` verifies under `desc.publicKey` against the shared random oracle cache. -/
noncomputable def omufVerifyClaims (desc : RSADesc) :
    List Claim → StateT (List (List Bool × ℕ)) PMF Bool
  | [] => fun cache => PMF.pure (true, cache)
  | c :: cs => fun cache => do
      let res ← memoize (fun _ => sampleUnitResidue desc) c.message cache
      let rest ← omufVerifyClaims desc cs res.2
      PMF.pure (verify desc.publicKey res.1 c.signature && rest.1, rest.2)

/-- Single-instance FDH-ROM Chaum blind RSA one-more unforgeability experiment for
`desc : RSADesc`. -/
noncomputable def omufExperiment (desc : RSADesc) (A : OMUFAdversary) (n : ℕ) : Game := do
  let (claims, cache, signCount) ←
    ProbOracleComp.runWith (omufOracle desc) (A n (encRSAPublicKey desc.publicKey)) ([], 0)
  if (claims.map Claim.message).Nodup ∧ signCount < claims.length then
    (Prod.fst <$> omufVerifyClaims desc claims cache)
  else
    PMF.pure false

/-- Asymptotic FDH-ROM Chaum blind RSA one-more unforgeability game for RSA key generator
`gen`. -/
noncomputable def omufGame (gen : RSAGen) (A : OMUFAdversary) (n : ℕ) : Game :=
  (gen n).bind fun desc => omufExperiment desc A n

/-- Uniform strict oracle-PPT one-more unforgeability (`OMUFSecure`) of FDH Chaum blind RSA over
`(ZMod N)ˣ` against adaptive blind-signing and random-oracle adversaries. -/
def OMUFSecure (gen : RSAGen) : Prop :=
  ∀ A : OMUFAdversary, IsOraclePPT (encList encClaim) A →
    Negligible fun n => Game.succProbability (omufGame gen A n)

/-! ### Certified reduction from `OMUF` to `OMRSA` -/

/-- Association list caching word-encoded random oracle responses `(msgWord, digestWord)`. -/
abbrev SimCache := List (List Bool × List Bool)

/-- Look up the first cached random oracle entry keyed by `msg`. -/
def findEntryByKey (cache : SimCache) (msg : List Bool) : Option (List Bool × List Bool) :=
  cache.find? fun entry => msg == entry.1

/-- Single-query stateful simulator translating FDH-ROM Chaum blind RSA oracle queries into
chosen-target one-more RSA queries against `cache`. -/
def simStep (caller : ℕ × List Bool) (req : Bool × List Bool) (cache : SimCache) :
    WordOracleComp Bool (List Bool × SimCache) :=
  if !req.1 then do
    let reply ← List.take caller.2.length <$> ProbOracleComp.query (true, req.2)
    pure (reply, cache)
  else
    (findEntryByKey cache req.2).elim
      (do
        let reply ← List.take caller.2.length <$> ProbOracleComp.query (false, [])
        pure (reply, (req.2, reply) :: cache))
      (fun entry => pure (entry.2, cache))

/-- Lazily resolves the head claim's message digest against the target oracle if absent from the
simulation cache. -/
def resolveStep (caller : ℕ × List Bool) (st : List Claim × SimCache) :
    WordOracleComp Bool (List Claim × SimCache) :=
  if st.1.isEmpty then
    pure ([], st.2)
  else
    let c := st.1.headD ⟨[], 0⟩
    let cs := st.1.tail
    (findEntryByKey st.2 c.message).elim
      (do
        let reply ← List.take caller.2.length <$> ProbOracleComp.query (false, [])
        pure (cs, (c.message, reply) :: st.2))
      (fun _ => pure (cs, st.2))

/-- Runs an FDH-ROM Chaum blind RSA adversary `A` with the stateful `simStep` oracle handler. -/
def runSimPhase (A : OMUFAdversary) (caller : ℕ × List Bool) :
    WordOracleComp Bool (List Claim × SimCache) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (simStep caller))
    (A caller.1 caller.2)).run []

/-- Iterates `resolveStep` over all remaining output claims so every claim message appears in the
resolved target cache. -/
def resolveClaimsPhase (caller : ℕ × List Bool) (init : List Claim × SimCache) :
    WordOracleComp Bool (List Claim × SimCache) :=
  OracleComp.iterate init.1.length (resolveStep caller) init

/-- Certified reduction turning an FDH-ROM Chaum blind RSA adversary `A` into a chosen-target
one-more RSA adversary `omufToOMRSA A`: simulates random-oracle calls with cached draws from
OMRSA's target oracle, forwards blind-signing calls to OMRSA's inversion oracle, lazily resolves
any unqueried claim messages, and maps each claim message to its chronological target index. -/
def omufToOMRSA (A : OMUFAdversary) : OMRSAAdversary := fun n pkBits => do
  let res ← runSimPhase A (n, pkBits)
  let resolved ← resolveClaimsPhase (n, pkBits) res
  let keys := resolved.2.reverse.map Prod.fst
  return res.1.map fun c => ⟨keys.idxOf c.message, c.signature⟩

/-! ### Uniform strict oracle-PPT certificate for `omufToOMRSA` -/

private theorem isOraclePPTOn_simStep :
    IsOraclePPTOn
      (encHandlerCall (encProd encUnary encBits) encBool (encMemoCache encBits encBits))
      (encProd encBits (encMemoCache encBits encBits))
      (fun p => simStep p.1 p.2.1 p.2.2) := by
  let encIn := encHandlerCall (encProd encUnary encBits) encBool (encMemoCache encBits encBits)
  let encOut := encProd encBits (encMemoCache encBits encBits)
  have hcaller : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Bool × List Bool) × SimCache => p.1) encIn
      (encProd encUnary encBits) := by fun_prop
  have hlimit : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Bool × List Bool) × SimCache => p.1.2.length) encIn encUnary := by
    have hp := ComputableInPolyTime.snd encUnary encBits
    exact ComputableInPolyTime.length_bits_comp (hp.comp hcaller)
  have hreqWord : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Bool × List Bool) × SimCache => p.2.1.2) encIn encBits := by
    have h1 := ComputableInPolyTime.snd (encProd encUnary encBits)
      (encProd (encProd encBool encBits) (encMemoCache encBits encBits))
    exact h1.fst'.snd'
  have hcache : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Bool × List Bool) × SimCache => p.2.2) encIn
      (encMemoCache encBits encBits) := by fun_prop
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Bool × List Bool) × SimCache => !p.2.1.1) encIn encBool := by
    fun_prop
  have hSignBranch : IsOraclePPTOn encIn encOut (fun p => do
      let reply ← List.take p.1.2.length <$>
        ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, p.2.1.2)
      pure (reply, p.2.2)) := by
    refine IsOraclePPTOn.bind_with
      (IsOraclePPTOn.query_take (Operation := Bool) true hreqWord hlimit) ?_
    exact (ComputableInPolyTime.snd encIn encBits |>.prod
      (hcache.comp (ComputableInPolyTime.fst encIn encBits))).isOraclePPTOn
  have hfound : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Bool × List Bool) × SimCache => findEntryByKey p.2.2 p.2.1.2)
      encIn (encSilentOption (encProd encBits encBits)) := by
    unfold findEntryByKey
    exact ComputableInPolyTime.findWithInput hcache (by fun_prop)
  have hHashMiss : IsOraclePPTOn encIn encOut (fun p => do
      let reply ← List.take p.1.2.length <$>
        ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, [])
      pure (reply, (p.2.1.2, reply) :: p.2.2)) := by
    refine IsOraclePPTOn.bind_with
      (IsOraclePPTOn.query_take (Operation := Bool) false (ComputableInPolyTime.const []) hlimit) ?_
    have hpar := ComputableInPolyTime.fst encIn encBits
    have hrep := ComputableInPolyTime.snd encIn encBits
    have hcons : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × (Bool × List Bool) × SimCache) × List Bool =>
          (q.1.2.1.2, q.2) :: q.1.2.2)
        (encProd encIn encBits) (encMemoCache encBits encBits) :=
      ComputableInPolyTime.cons' ((hreqWord.comp hpar).prod hrep) (hcache.comp hpar)
    exact (hrep.prod hcons).isOraclePPTOn
  have hHashHit : IsOraclePPTOn (Operation := Bool) (encProd encIn (encProd encBits encBits)) encOut
      (fun q => pure (q.2.2, q.1.2.2)) := by
    have hpar := ComputableInPolyTime.fst encIn (encProd encBits encBits)
    have hentry := ComputableInPolyTime.snd encIn (encProd encBits encBits)
    exact (hentry.snd'.prod (hcache.comp hpar)).isOraclePPTOn
  have hHashBranch : IsOraclePPTOn encIn encOut (fun p =>
      (findEntryByKey p.2.2 p.2.1.2).elim
        (do
          let reply ← List.take p.1.2.length <$> ProbOracleComp.query (false, [])
          pure (reply, (p.2.1.2, reply) :: p.2.2))
        (fun entry => pure (entry.2, p.2.2))) :=
    IsOraclePPTOn.optionElim hfound hHashMiss hHashHit
  exact (IsOraclePPTOn.cond hcond hSignBranch hHashBranch).of_eq fun _ => rfl

private theorem simStep_bounds (caller : ℕ × List Bool) (req : Bool × List Bool)
    (cache : SimCache) (hcache : ∀ e ∈ cache, e.2.length ≤ caller.2.length)
    (res : List Bool × SimCache) (hres : res ∈ OracleComp.support (simStep caller req cache)) :
    (∀ e ∈ res.2, e.2.length ≤ caller.2.length) ∧
      res.1.length ≤ 4 * req.2.length + 2 * caller.2.length + 3 ∧
      (encMemoCache encBits encBits res.2).length ≤
        (encMemoCache encBits encBits cache).length +
          (4 * req.2.length + 2 * caller.2.length + 3) := by
  unfold simStep at hres
  split_ifs at hres with hsign
  · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.mem_supportWith_map_iff, OracleComp.supportWith_pure,
      Set.mem_singleton_iff] at hres
    obtain ⟨raw, ⟨raw0, _, rfl⟩, hres⟩ := hres
    rw [hres]
    exact ⟨hcache, (List.length_take_le _ _).trans (by omega), Nat.le_add_right _ _⟩
  · cases hfind : findEntryByKey cache req.2 with
    | some entry =>
      rw [hfind, Option.elim_some, OracleComp.support, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hres
      subst res
      have hmem : entry ∈ cache := List.mem_of_find?_eq_some hfind
      exact ⟨hcache, (hcache entry hmem).trans (by omega), Nat.le_add_right _ _⟩
    | none =>
      rw [hfind, Option.elim_none] at hres
      simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.mem_supportWith_map_iff, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hres
      obtain ⟨raw, ⟨raw0, _, rfl⟩, hres⟩ := hres
      rw [hres]
      refine ⟨?_, (List.length_take_le _ _).trans (by omega), ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact List.length_take_le _ _
        · exact hcache e he
      · have htake : (raw0.take caller.2.length).length ≤ caller.2.length :=
          List.length_take_le _ _
        enc_len [encMemoCache]

private theorem isOraclePPTOn_runSimPhase {A : OMUFAdversary}
    (hA : IsOraclePPT (encList encClaim) A) :
    IsOraclePPTOn (encProd encUnary encBits)
      (encProd (encList encClaim) (encMemoCache encBits encBits)) (runSimPhase A) := by
  let bound : (ℕ × List Bool) → List Bool → ℕ :=
    fun caller reqWord => 4 * reqWord.length + 2 * caller.2.length + 3
  have hres : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => bound p.1 p.2)
      (encProd (encProd encUnary encBits) encBits) encUnary := by
    have hleft := ComputableInPolyTime.fst (encProd encUnary encBits) encBits
    have hright := ComputableInPolyTime.snd (encProd encUnary encBits) encBits
    have hp := (ComputableInPolyTime.snd encUnary encBits).comp hleft
    have ha := ComputableInPolyTime.length_bits_comp hp
    have hr := ComputableInPolyTime.length_bits_comp hright
    dsimp only [bound]
    fun_prop
  exact (hA.run_interpret_preprocess_open (operationEncoding := encBool)
    (stateEncoding := encMemoCache encBits encBits)
    (handler := simStep) (resources := bound)
    ComputableInPolyTime.id' isOraclePPTOn_simStep
    (ComputableInPolyTime.const [])
    (fun caller cache => ∀ e ∈ cache, e.2.length ≤ caller.2.length)
    (fun _ _ h => absurd h List.not_mem_nil) hres simStep_bounds).of_eq fun _ => rfl

private theorem isOraclePPTOn_resolveStep :
    IsOraclePPTOn
      (encProd
        (encProd (encProd encUnary encBits)
          (encProd (encList encClaim) (encMemoCache encBits encBits)))
        (encProd (encList encClaim) (encMemoCache encBits encBits)))
      (encProd (encList encClaim) (encMemoCache encBits encBits))
      (fun pair => resolveStep pair.1.1 pair.2) := by
  let encCaller := encProd encUnary encBits
  let encState := encProd (encList encClaim) (encMemoCache encBits encBits)
  let encMid := encProd encCaller encState
  let encIn := encProd encMid encState
  have hcaller : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List Claim × SimCache)) × (List Claim × SimCache) =>
        q.1.1) encIn encCaller :=
    (ComputableInPolyTime.fst encMid encState).fst'
  have hst : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List Claim × SimCache)) × (List Claim × SimCache) => q.2)
      encIn encState := by fun_prop
  have hclaims : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List Claim × SimCache)) × (List Claim × SimCache) =>
        q.2.1) encIn (encList encClaim) := hst.fst'
  have hcache : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List Claim × SimCache)) × (List Claim × SimCache) =>
        q.2.2) encIn (encMemoCache encBits encBits) := hst.snd'
  have hempty : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List Claim × SimCache)) × (List Claim × SimCache) =>
        q.2.1.isEmpty) encIn encBool :=
    (ComputableInPolyTime.listIsEmpty' encClaim).comp hclaims
  have hhead : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List Claim × SimCache)) × (List Claim × SimCache) =>
        q.2.1.headD ⟨[], 0⟩) encIn encClaim :=
    ComputableInPolyTime.listHeadDWithInput hclaims (ComputableInPolyTime.const (⟨[], 0⟩ : Claim))
  have htail : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List Claim × SimCache)) × (List Claim × SimCache) =>
        q.2.1.tail) encIn (encList encClaim) :=
    (ComputableInPolyTime.listTail encClaim).comp hclaims
  have hmsg : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List Claim × SimCache)) × (List Claim × SimCache) =>
        (q.2.1.headD ⟨[], 0⟩).message) encIn encBits := by fun_prop
  have hfound : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List Claim × SimCache)) × (List Claim × SimCache) =>
        findEntryByKey q.2.2 (q.2.1.headD ⟨[], 0⟩).message)
      encIn (encSilentOption (encProd encBits encBits)) := by
    unfold findEntryByKey
    exact ComputableInPolyTime.findWithInput hcache (by fun_prop)
  have hlimit : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List Claim × SimCache)) × (List Claim × SimCache) =>
        q.1.1.2.length) encIn encUnary :=
    ComputableInPolyTime.length_bits_comp
      ((ComputableInPolyTime.snd encUnary encBits).comp hcaller)
  have hNil : IsOraclePPTOn (Operation := Bool) encIn encState (fun q => pure ([], q.2.2)) :=
    ((ComputableInPolyTime.const ([] : List Claim)).prod hcache).isOraclePPTOn
  have hMiss : IsOraclePPTOn encIn encState (fun q => do
      let reply ← List.take q.1.1.2.length <$>
        ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, [])
      pure (q.2.1.tail, ((q.2.1.headD ⟨[], 0⟩).message, reply) :: q.2.2)) := by
    refine IsOraclePPTOn.bind_with
      (IsOraclePPTOn.query_take (Operation := Bool) false (ComputableInPolyTime.const []) hlimit) ?_
    have hpar := ComputableInPolyTime.fst encIn encBits
    have hrep := ComputableInPolyTime.snd encIn encBits
    have hcons : ComputableInPolyTime
        (fun r : (((ℕ × List Bool) × (List Claim × SimCache)) ×
            (List Claim × SimCache)) × List Bool =>
          ((r.1.2.1.headD ⟨[], 0⟩).message, r.2) :: r.1.2.2)
        (encProd encIn encBits) (encMemoCache encBits encBits) :=
      ComputableInPolyTime.cons' ((hmsg.comp hpar).prod hrep) (hcache.comp hpar)
    exact ((htail.comp hpar).prod hcons).isOraclePPTOn
  have hHit : IsOraclePPTOn (Operation := Bool) (encProd encIn (encProd encBits encBits)) encState
      (fun r => pure (r.1.2.1.tail, r.1.2.2)) := by
    have hpar := ComputableInPolyTime.fst encIn (encProd encBits encBits)
    exact ((htail.comp hpar).prod (hcache.comp hpar)).isOraclePPTOn
  have hNonEmpty : IsOraclePPTOn encIn encState (fun q =>
      (findEntryByKey q.2.2 (q.2.1.headD ⟨[], 0⟩).message).elim
        (do
          let reply ← List.take q.1.1.2.length <$> ProbOracleComp.query (false, [])
          pure (q.2.1.tail, ((q.2.1.headD ⟨[], 0⟩).message, reply) :: q.2.2))
        (fun _ => pure (q.2.1.tail, q.2.2))) :=
    IsOraclePPTOn.optionElim hfound hMiss hHit
  exact (IsOraclePPTOn.cond hempty hNil hNonEmpty).of_eq fun _ => rfl

private theorem resolveStep_growth (p : (ℕ × List Bool) × (List Claim × SimCache))
    (st next : List Claim × SimCache) (hnext : next ∈ OracleComp.support (resolveStep p.1 st)) :
    (encProd (encList encClaim) (encMemoCache encBits encBits) next).length ≤
      (encProd (encList encClaim) (encMemoCache encBits encBits) st).length +
        (2 * p.1.2.length + 3) := by
  rcases p with ⟨caller, _⟩
  rcases st with ⟨claims, cache⟩
  cases claims with
  | nil =>
    simp only [resolveStep, List.isEmpty_nil, ↓reduceIte, OracleComp.support,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hnext
    subst next
    exact Nat.le_add_right _ _
  | cons c cs =>
    simp only [resolveStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      List.tail_cons] at hnext
    cases hfind : findEntryByKey cache c.message with
    | some entry =>
      rw [hfind, Option.elim_some, OracleComp.support, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hnext
      subst next
      enc_len [encClaim_apply, encMemoCache]
    | none =>
      rw [hfind, Option.elim_none] at hnext
      simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.mem_supportWith_map_iff, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hnext
      obtain ⟨raw, ⟨raw0, _, rfl⟩, hnext⟩ := hnext
      rw [hnext]
      have htake : (raw0.take caller.2.length).length ≤ caller.2.length := List.length_take_le _ _
      enc_len [encClaim_apply, encMemoCache]

private theorem isOraclePPTOn_resolveClaimsPhase :
    IsOraclePPTOn
      (encProd (encProd encUnary encBits)
        (encProd (encList encClaim) (encMemoCache encBits encBits)))
      (encProd (encList encClaim) (encMemoCache encBits encBits))
      (fun p => resolveClaimsPhase p.1 p.2) := by
  let encCaller := encProd encUnary encBits
  let encState := encProd (encList encClaim) (encMemoCache encBits encBits)
  let encIn := encProd encCaller encState
  have hcount : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Claim × SimCache) => p.2.1.length) encIn encUnary := by
    fun_prop
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Claim × SimCache) => p.2) encIn encState := by fun_prop
  have hpoly : PolyBounded (fun p : (ℕ × List Bool) × (List Claim × SimCache) => (encIn p).length)
      (fun p => 2 * p.1.2.length + 3) := by
    refine PolyBounded.of_forall_le 1 1 fun p => ?_
    dsimp only [encIn, encCaller, encState]
    simp only [one_mul, pow_one]
    enc_len [encMemoCache]
  exact IsOraclePPTOn.iterateWith_of_bounded_growth hcount hinit isOraclePPTOn_resolveStep
    hpoly resolveStep_growth

private theorem list_idxOf_beq_eq {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    (x : α) (xs : List α) :
    @List.idxOf α ‹BEq α› x xs = @List.idxOf α instBEqOfDecidableEq x xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.idxOf_cons, ih]
    by_cases h : hd = x
    · simp [h]
    · simp [h]

/-- `omufToOMRSA A` is uniform strict oracle-PPT whenever `A` is uniform strict oracle-PPT. -/
theorem isOraclePPT_omufToOMRSA {A : OMUFAdversary} (hA : IsOraclePPT (encList encClaim) A) :
    IsOraclePPT (encList encOMRSAClaim) (omufToOMRSA A) := by
  let encCaller := encProd encUnary encBits
  let encState := encProd (encList encClaim) (encMemoCache encBits encBits)
  let encMid := encProd encCaller encState
  let convert : (ℕ × List Bool) × (List Claim × SimCache) → List Claim × SimCache →
      List OMRSAClaim :=
    fun p resolved =>
      let keys := resolved.2.reverse.map Prod.fst
      p.2.1.map fun c => ⟨keys.idxOf c.message, c.signature⟩
  have hkeys : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List Claim × SimCache)) × (List Claim × SimCache) =>
        q.2.2.reverse.map Prod.fst)
      (encProd encMid encState) (encList encBits) := by
    have hrev : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × (List Claim × SimCache)) × (List Claim × SimCache) =>
          q.2.2.reverse)
        (encProd encMid encState) (encMemoCache encBits encBits) := by fun_prop
    exact ComputableInPolyTime.mapWithInput hrev (by fun_prop)
  have hidx : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × (List Claim × SimCache)) × (List Claim × SimCache)) × Claim =>
        (r.1.2.2.reverse.map Prod.fst).idxOf r.2.message)
      (encProd (encProd encMid encState) encClaim) encNat := by
    have hidxUnary : ComputableInPolyTime
        (fun r : (((ℕ × List Bool) × (List Claim × SimCache)) ×
            (List Claim × SimCache)) × Claim =>
          (r.1.2.2.reverse.map Prod.fst).idxOf r.2.message)
        (encProd (encProd encMid encState) encClaim) encUnary := by
      have hk := hkeys.comp (ComputableInPolyTime.fst (encProd encMid encState) encClaim)
      have hm : ComputableInPolyTime
          (fun r : (((ℕ × List Bool) × (List Claim × SimCache)) ×
              (List Claim × SimCache)) × Claim => r.2.message)
          (encProd (encProd encMid encState) encClaim) encBits := by fun_prop
      have hcomp := (ComputableInPolyTime.idxOf encBits).comp (hk.prod hm)
      have hfun : ((fun p : List (List Bool) × List Bool =>
          @List.idxOf (List Bool) instBEqOfDecidableEq p.2 p.1) ∘
          fun a : (((ℕ × List Bool) × (List Claim × SimCache)) ×
              (List Claim × SimCache)) × Claim =>
            (((fun q => q.2.2.reverse.map Prod.fst) ∘ fun p => p.1) a, a.2.message)) =
          fun r => (r.1.2.2.reverse.map Prod.fst).idxOf r.2.message :=
        funext fun r => (list_idxOf_beq_eq r.2.message _).symm
      rw [← hfun]
      exact hcomp
    exact ComputableInPolyTime.unary_to_binary.comp hidxUnary
  have hmap : ComputableInPolyTime (fun q => convert q.1 q.2)
      (encProd encMid encState) (encList encOMRSAClaim) := by
    have hclaims : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × (List Claim × SimCache)) × (List Claim × SimCache) =>
          q.1.2.1)
        (encProd encMid encState) (encList encClaim) := by fun_prop
    refine ComputableInPolyTime.mapWithInput hclaims ?_
    have hsig : ComputableInPolyTime
        (fun r : (((ℕ × List Bool) × (List Claim × SimCache)) ×
            (List Claim × SimCache)) × Claim => r.2.signature)
        (encProd (encProd encMid encState) encClaim) encNat := by fun_prop
    fun_prop
  have hResolveAndMap : IsOraclePPTOn encMid (encList encOMRSAClaim)
      (fun p => (fun resolved => convert p resolved) <$> resolveClaimsPhase p.1 p.2) :=
    isOraclePPTOn_resolveClaimsPhase.map_with hmap
  have hPair : IsOraclePPTOn encCaller encMid
      (fun p => (fun res => (p, res)) <$> runSimPhase A p) :=
    (isOraclePPTOn_runSimPhase hA).keep_input
  exact (hPair.bind hResolveAndMap).of_eq fun p => by
    dsimp only [omufToOMRSA, convert]
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]

/-! ### Exact lockstep correspondence between `omufGame` and `omrsaGame` -/

private noncomputable def omrsaSimOracle (desc : RSADesc) (n : ℕ) (q : Bool × List Bool)
    (st : SimCache × (List ℕ × ℕ)) : PMF (List Bool × SimCache × (List ℕ × ℕ)) :=
  (ProbOracleComp.runWith (omrsaOracle desc)
    (simStep (n, encRSAPublicKey desc.publicKey) q st.1) st.2).map fun x =>
      (x.1.1, x.1.2, x.2)

private def simRel (desc : RSADesc) (st : SimCache × (List ℕ × ℕ)) : Prop :=
  (st.1.map Prod.fst).Nodup ∧
    (∀ e ∈ st.1, ∃ y < desc.modulus, Nat.Coprime y desc.modulus ∧ e.2 = encNat y) ∧
    st.1.reverse.map (fun e => Decoder.nat.decode e.2) = st.2.1

private def reprState (st : SimCache × (List ℕ × ℕ)) : List (List Bool × ℕ) × ℕ :=
  (st.1.map fun e => (e.1, Decoder.nat.decode e.2), st.2.2)

private theorem simCache_lookup_eq {desc : RSADesc} {cache : SimCache}
    (hcache : ∀ e ∈ cache, ∃ y < desc.modulus, Nat.Coprime y desc.modulus ∧ e.2 = encNat y)
    (msg : List Bool) :
    (cache.map fun e => (e.1, Decoder.nat.decode e.2)).lookup msg =
      (findEntryByKey cache msg).map fun e => Decoder.nat.decode e.2 := by
  induction cache with
  | nil =>
    simp only [findEntryByKey, List.map_nil, List.lookup_nil, List.find?_nil, Option.map_none]
  | cons hd tl ih =>
    simp only [List.map_cons, List.lookup_cons, findEntryByKey, List.find?_cons]
    by_cases h : msg == hd.1
    · simp only [h, Option.map_some]
    · simp only [h, Option.map]
      exact ih (fun e he => hcache e (List.mem_cons_of_mem _ he))

private theorem not_mem_fst_of_findEntryByKey_none {cache : SimCache} {arg : List Bool}
    (hfind : findEntryByKey cache arg = none) : arg ∉ cache.map Prod.fst := by
  induction cache with
  | nil => simp only [List.map_nil, List.not_mem_nil, not_false_eq_true]
  | cons hd tl ih =>
    simp only [findEntryByKey, List.find?_cons] at hfind
    by_cases hk : arg == hd.1
    · simp only [hk] at hfind
      cases hfind
    · simp only [hk] at hfind
      have hne : arg ≠ hd.1 := fun h => by subst h; simp at hk
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨hne, ih hfind⟩

private theorem simStep_preserves_simRel (desc : RSADesc) (n : ℕ) (q : Bool × List Bool)
    (st : SimCache × (List ℕ × ℕ)) (hs : simRel desc st) (a : List Bool)
    (st' : SimCache × (List ℕ × ℕ))
    (hst' : (a, st') ∈ (omrsaSimOracle desc n q st).support) :
    simRel desc st' := by
  rcases st with ⟨cache, targets, invCount⟩
  rcases q with ⟨op, arg⟩
  cases op with
  | false =>
    simp only [omrsaSimOracle, simStep, Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      omrsaOracle, PMF.map, PMF.pure_bind, Prod.map_apply, id_eq, Function.comp_def,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hst'
    rcases hst' with ⟨ha, rfl, rfl, rfl⟩
    exact hs
  | true =>
    cases hfind : findEntryByKey cache arg with
    | some entry =>
      simp only [omrsaSimOracle, simStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfind,
        Option.elim_some, ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind,
        Function.comp_def, PMF.mem_support_pure_iff, Prod.mk.injEq] at hst'
      rcases hst' with ⟨ha, rfl, rfl, rfl⟩
      exact hs
    | none =>
      simp only [omrsaSimOracle, simStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfind,
        Option.elim_none, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, omrsaOracle, PMF.map,
        PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq,
        Function.comp_def, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hst'
      obtain ⟨y, hy, ha, hst'⟩ := hst'
      rcases hst' with ⟨rfl, rfl, rfl⟩
      have hyB := mem_support_sampleUnitResidue hy
      have htake : (encNat y).take (encRSAPublicKey desc.publicKey).length = encNat y :=
        List.take_of_length_le (length_encNat_le_encRSAPublicKey desc.publicKey hyB.1)
      have hnotin := not_mem_fst_of_findEntryByKey_none hfind
      rw [htake]
      refine ⟨List.nodup_cons.mpr ⟨hnotin, hs.1⟩, ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨y, hyB.1, hyB.2, rfl⟩
        · exact hs.2.1 e he
      · simp only [List.reverse_cons, List.map_append, List.map_singleton, Decoder.nat.decode_enc]
        rw [hs.2.2]

private theorem omrsaSimOracle_commutes (desc : RSADesc) (n : ℕ) (q : Bool × List Bool)
    (st : SimCache × (List ℕ × ℕ)) (hs : simRel desc st) :
    (omrsaSimOracle desc n q st).map (fun (a, s') => (a, reprState s')) =
      omufOracle desc q (reprState st) := by
  rcases st with ⟨cache, targets, invCount⟩
  rcases q with ⟨op, arg⟩
  cases op with
  | false =>
    have htake : (signWordAnswer desc arg).take (encRSAPublicKey desc.publicKey).length =
        signWordAnswer desc arg :=
      List.take_of_length_le (length_signWordAnswer_le desc arg)
    simp only [omrsaSimOracle, simStep, Bool.not_false, ↓reduceIte, omrsaOracle, omufOracle,
      reprState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind,
      Prod.map_apply, id_eq, Function.comp_def, htake]
  | true =>
    cases hfind : findEntryByKey cache arg with
    | some entry =>
      have hmem : entry ∈ cache := List.mem_of_find?_eq_some hfind
      obtain ⟨y, _, _, hy⟩ := hs.2.1 entry hmem
      have he2 : Decoder.nat.decode entry.2 = y := by
        rw [hy, Decoder.nat.decode_enc]
      have hlook : (cache.map fun e => (e.1, Decoder.nat.decode e.2)).lookup arg = some y := by
        rw [simCache_lookup_eq hs.2.1 arg, hfind, Option.map_some, he2]
      simp only [omrsaSimOracle, simStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfind,
        Option.elim_some, omufOracle, reprState, hlook, memoize, hy,
        ProbOracleComp.runWith_pure, PMF.map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.pure_bind, Function.comp_def]
    | none =>
      have hlook : (cache.map fun e => (e.1, Decoder.nat.decode e.2)).lookup arg = none := by
        rw [simCache_lookup_eq hs.2.1 arg, hfind, Option.map_none]
      simp only [omrsaSimOracle, simStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfind,
        Option.elim_none, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, omrsaOracle, omufOracle,
        reprState, memoize, hlook, PMF.map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq, Function.comp_def]
      refine Probability.PMF.bind_congr_on_support (sampleUnitResidue desc) _ _ fun y hy => ?_
      have hyB := mem_support_sampleUnitResidue hy
      have htake : (encNat y).take (encRSAPublicKey desc.publicKey).length = encNat y :=
        List.take_of_length_le (length_encNat_le_encRSAPublicKey desc.publicKey hyB.1)
      simp only [htake, List.map_cons, Decoder.nat.decode_enc]

private noncomputable def resolveDigestList (desc : RSADesc) :
    List Claim → StateT (List (List Bool × ℕ)) PMF Unit
  | [] => fun cache => PMF.pure ((), cache)
  | c :: cs => fun cache => do
      let res ← memoize (fun _ => sampleUnitResidue desc) c.message cache
      resolveDigestList desc cs res.2

private theorem not_mem_fst_of_lookup_none {α β : Type*} [BEq α] [LawfulBEq α]
    {L : List (α × β)} {k : α} (h : L.lookup k = none) : k ∉ L.map Prod.fst := by
  induction L with
  | nil => simp only [List.map_nil, List.not_mem_nil, not_false_eq_true]
  | cons hd tl ih =>
    dsimp only [List.lookup] at h
    by_cases hk : k == hd.1
    · rw [hk] at h
      dsimp only at h
      cases h
    · have hne : (k == hd.1) = false := Bool.eq_false_iff.mpr hk
      rw [hne] at h
      dsimp only at h
      have hne' : k ≠ hd.1 := fun hkm => by subst hkm; simp at hk
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨hne', ih h⟩

private theorem memoize_nodup_mono {desc : RSADesc} {msg : List Bool}
    {cache cache' : List (List Bool × ℕ)} {y : ℕ}
    (hnodup : (cache.map Prod.fst).Nodup)
    (hm : (y, cache') ∈ (memoize (fun _ => sampleUnitResidue desc) msg cache).support) :
    (cache'.map Prod.fst).Nodup ∧
      (∀ k v, cache.lookup k = some v → cache'.lookup k = some v) ∧
      cache'.lookup msg = some y := by
  cases h : cache.lookup msg with
  | some y₀ =>
    simp only [memoize, h, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨hnodup, fun _ _ => id, h⟩
  | none =>
    simp only [memoize, h, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    obtain ⟨y', _, hy, rfl⟩ := hm
    subst hy
    have hnotin : msg ∉ cache.map Prod.fst := not_mem_fst_of_lookup_none h
    refine ⟨List.nodup_cons.mpr ⟨hnotin, hnodup⟩, fun k v hk => ?_, List.lookup_cons_self⟩
    have hne : (k == msg) = false := Bool.eq_false_iff.mpr fun hkm => by
      rw [beq_iff_eq] at hkm
      subst hkm
      rw [h] at hk
      cases hk
    simp only [List.lookup_cons, hne, hk]

private theorem resolveDigestList_nodup_mono {desc : RSADesc} (cs : List Claim)
    {cache cache' : List (List Bool × ℕ)} (hnodup : (cache.map Prod.fst).Nodup)
    (hm : ((), cache') ∈ (resolveDigestList desc cs cache).support) :
    (cache'.map Prod.fst).Nodup ∧
      (∀ k v, cache.lookup k = some v → cache'.lookup k = some v) := by
  induction cs generalizing cache with
  | nil =>
    simp only [resolveDigestList, PMF.mem_support_pure_iff, Prod.mk.injEq, true_and] at hm
    subst hm
    exact ⟨hnodup, fun _ _ => id⟩
  | cons c cs ih =>
    simp only [resolveDigestList, PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨y, c₁⟩, hc₁, hcs⟩ := hm
    obtain ⟨hn1, hm1, _⟩ := memoize_nodup_mono hnodup hc₁
    obtain ⟨hn2, hm2⟩ := ih hn1 hcs
    exact ⟨hn2, fun k v hk => hm2 k v (hm1 k v hk)⟩

private theorem omufVerifyClaims_eq_resolveDigestList (desc : RSADesc) (cs : List Claim)
    (cache : List (List Bool × ℕ)) (hnodup : (cache.map Prod.fst).Nodup) :
    (omufVerifyClaims desc cs cache).map Prod.fst =
      (resolveDigestList desc cs cache).map fun (_, finalCache) =>
        cs.all fun c =>
          verify desc.publicKey ((finalCache.lookup c.message).getD 0) c.signature := by
  induction cs generalizing cache with
  | nil => simp [omufVerifyClaims, resolveDigestList]
  | cons c cs ih =>
    simp only [omufVerifyClaims, resolveDigestList, PMF.map, PMF.monad_bind_eq_bind,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun x hc₁ => ?_
    rcases x with ⟨y, c₁⟩
    dsimp only at hc₁ ⊢
    obtain ⟨hn1, _, hl1⟩ := memoize_nodup_mono hnodup hc₁
    have hIH := ih c₁ hn1
    simp only [PMF.map, Function.comp_def] at hIH
    have hL : ((omufVerifyClaims desc cs c₁).bind fun rest =>
        PMF.pure (verify desc.publicKey y c.signature && rest.1)) =
        ((omufVerifyClaims desc cs c₁).bind fun x => PMF.pure x.1).bind
          (fun b => PMF.pure (verify desc.publicKey y c.signature && b)) := by
      simp only [PMF.bind_bind, PMF.pure_bind]
    rw [hL, hIH, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun x₂ hc₂ => ?_
    rcases x₂ with ⟨_, c₂⟩
    dsimp only at hc₂ ⊢
    obtain ⟨_, hm2⟩ := resolveDigestList_nodup_mono cs hn1 hc₂
    have hget : (c₂.lookup c.message).getD 0 = y := by
      rw [hm2 c.message y hl1]
      rfl
    simp only [PMF.pure_bind, List.all_cons, hget]

private theorem lookup_eq_some_of_mem_nodup {α β : Type*} [BEq α] [LawfulBEq α]
    {L : List (α × β)} (hnodup : (L.map Prod.fst).Nodup) {k : α} {v : β}
    (hmem : (k, v) ∈ L) : L.lookup k = some v := by
  induction L with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [List.lookup]
    · by_cases hk : k == hd.1
      · rw [beq_iff_eq] at hk
        subst hk
        exact absurd (List.mem_map.mpr ⟨(hd.1, v), htl, rfl⟩) hnodup.1
      · have hne : (k == hd.1) = false := Bool.eq_false_iff.mpr hk
        simp [List.lookup, hne, ih hnodup.2 htl]

private theorem lookup_reverse_idxOf {cache : SimCache} (hnodup : (cache.map Prod.fst).Nodup)
    {m : List Bool} (hm : m ∈ cache.map Prod.fst) :
    (cache.reverse.map fun e => Decoder.nat.decode e.2)[(cache.reverse.map Prod.fst).idxOf m]? =
      (cache.map fun e => (e.1, Decoder.nat.decode e.2)).lookup m := by
  let L := cache.reverse
  have hmL : m ∈ L.map Prod.fst := by
    simpa [L, List.map_reverse, List.mem_reverse] using hm
  have hltMap : (L.map Prod.fst).idxOf m < (L.map Prod.fst).length :=
    List.idxOf_lt_length_of_mem hmL
  have hlt : (L.map Prod.fst).idxOf m < L.length := by
    simpa only [List.length_map] using hltMap
  have hgetFst : (L.map Prod.fst)[(L.map Prod.fst).idxOf m] = m :=
    List.getElem_idxOf hltMap
  have hLidx : L[(L.map Prod.fst).idxOf m].1 = m := by
    simpa only [List.getElem_map] using hgetFst
  have hmemCache : L[(L.map Prod.fst).idxOf m] ∈ cache :=
    List.mem_reverse.mp (List.getElem_mem hlt)
  have hcacheNodup :
      ((cache.map fun e => (e.1, Decoder.nat.decode e.2)).map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def] using hnodup
  have hmemMapped : (m, Decoder.nat.decode L[(L.map Prod.fst).idxOf m].2) ∈
      cache.map fun e => (e.1, Decoder.nat.decode e.2) :=
    List.mem_map.mpr ⟨L[(L.map Prod.fst).idxOf m], hmemCache, Prod.ext hLidx rfl⟩
  have hrevLookup : (cache.map fun e => (e.1, Decoder.nat.decode e.2)).lookup m =
      some (Decoder.nat.decode L[(L.map Prod.fst).idxOf m].2) :=
    lookup_eq_some_of_mem_nodup hcacheNodup hmemMapped
  have hltDec : (L.map Prod.fst).idxOf m < (L.map fun e => Decoder.nat.decode e.2).length := by
    simpa only [List.length_map] using hlt
  rw [show cache.reverse = L from rfl, List.getElem?_eq_getElem hltDec, List.getElem_map]
  exact hrevLookup.symm

private theorem idxOf_nodup_of_nodup {α : Type*} [BEq α] [LawfulBEq α]
    {keys : List α} {xs : List α}
    (hmem : ∀ x ∈ xs, x ∈ keys) (hx : xs.Nodup) : (xs.map keys.idxOf).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hx
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun x hx' => hmem x (List.mem_cons_of_mem _ hx')) hx.2⟩
    intro hm
    obtain ⟨b, hb, hidx⟩ := List.mem_map.mp hm
    have hltA := List.idxOf_lt_length_of_mem (hmem a (List.mem_cons_self ..))
    have hltB := List.idxOf_lt_length_of_mem (hmem b (List.mem_cons_of_mem _ hb))
    have ha : keys[keys.idxOf a]? = some a := by
      rw [List.getElem?_eq_getElem hltA, List.getElem_idxOf hltA]
    have hbK : keys[keys.idxOf b]? = some b := by
      rw [List.getElem?_eq_getElem hltB, List.getElem_idxOf hltB]
    have hab : some b = some a := by
      rw [← hbK, hidx, ha]
    exact hx.1 ((Option.some.inj hab) ▸ hb)

private theorem omrsaAccept_of_simRel (desc : RSADesc) (claims : List Claim)
    (st : SimCache × (List ℕ × ℕ)) (hs : simRel desc st)
    (hmem : ∀ c ∈ claims, c.message ∈ st.1.map Prod.fst)
    (hnodup : (claims.map Claim.message).Nodup) (hlt : st.2.2 < claims.length)
    (hver : claims.all fun c => verify desc.publicKey
      (((reprState st).1.lookup c.message).getD 0) c.signature = true) :
    omrsaAccept desc.publicKey st.2.1 st.2.2
      (claims.map fun c => ⟨(st.1.reverse.map Prod.fst).idxOf c.message, c.signature⟩) = true := by
  unfold omrsaAccept
  have hkeysMem : ∀ m ∈ claims.map Claim.message, m ∈ st.1.reverse.map Prod.fst := by
    intro m hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    simpa [List.map_reverse, List.mem_reverse] using hmem c hc
  have hidxNodup : ((claims.map fun c =>
      (⟨(st.1.reverse.map Prod.fst).idxOf c.message, c.signature⟩ : OMRSAClaim)).map
      OMRSAClaim.targetIndex).Nodup := by
    simpa only [List.map_map, Function.comp_def] using idxOf_nodup_of_nodup hkeysMem hnodup
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, hidxNodup, hlt, and_self,
    true_and, List.all_map, List.all_eq_true, Function.comp_def] at hver ⊢
  intro c hc
  have hlook := lookup_reverse_idxOf hs.1 (hmem c hc)
  rw [hs.2.2] at hlook
  obtain ⟨e, heMem, heEq⟩ := List.mem_map.mp (hmem c hc)
  have hcacheNodup :
      ((st.1.map fun entry => (entry.1, Decoder.nat.decode entry.2)).map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def] using hs.1
  have hmemMapped : (c.message, Decoder.nat.decode e.2) ∈
      st.1.map fun entry => (entry.1, Decoder.nat.decode entry.2) :=
    List.mem_map.mpr ⟨e, heMem, Prod.ext heEq rfl⟩
  have hsome := lookup_eq_some_of_mem_nodup hcacheNodup hmemMapped
  rw [hlook, hsome]
  dsimp only
  have hc_ver := hver c hc
  dsimp only [reprState] at hc_ver
  rw [hsome, Option.getD_some] at hc_ver
  exact hc_ver

private theorem resolveStep_sim (desc : RSADesc) (n : ℕ) (c : Claim) (cs : List Claim)
    (st : SimCache × (List ℕ × ℕ)) (hs : simRel desc st) :
    let runOne := ProbOracleComp.runWith (omrsaOracle desc)
      (resolveStep (n, encRSAPublicKey desc.publicKey) (c :: cs, st.1)) st.2
    (∀ x ∈ runOne.support, x.1.1 = cs ∧ simRel desc (x.1.2, x.2) ∧
      x.2.2 = st.2.2 ∧ c.message ∈ x.1.2.map Prod.fst ∧
      ∀ m ∈ st.1.map Prod.fst, m ∈ x.1.2.map Prod.fst) ∧
    runOne.map (fun x => (reprState (x.1.2, x.2)).1) =
      (memoize (fun _ => sampleUnitResidue desc) c.message (reprState st).1).map Prod.snd := by
  dsimp only
  rcases st with ⟨cache, targets, invCount⟩
  simp only [resolveStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
    List.tail_cons]
  cases hfind : findEntryByKey cache c.message with
  | some entry =>
    have hmem : entry ∈ cache := List.mem_of_find?_eq_some hfind
    have hlook : (cache.map fun e => (e.1, Decoder.nat.decode e.2)).lookup c.message =
        some (Decoder.nat.decode entry.2) := by
      simp [simCache_lookup_eq hs.2.1 c.message, hfind]
    have hcMem : c.message ∈ cache.map Prod.fst := by
      have heq : c.message == entry.1 := (List.find?_eq_some_iff_append.mp hfind).1
      rw [beq_iff_eq] at heq
      exact List.mem_map.mpr ⟨entry, hmem, heq.symm⟩
    simp only [Option.elim_some, ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff, forall_eq, hs, hcMem, imp_self, forall_const,
      and_self, hlook, memoize, PMF.map, PMF.monad_pure_eq_pure, PMF.pure_bind,
      Function.comp_def, reprState, and_self]
  | none =>
    have hlook : (cache.map fun e => (e.1, Decoder.nat.decode e.2)).lookup c.message = none := by
      simp [simCache_lookup_eq hs.2.1 c.message, hfind]
    have hnotin := not_mem_fst_of_findEntryByKey_none hfind
    simp only [Option.elim_none, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, omrsaOracle, PMF.map,
      PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq,
      Function.comp_def, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨rem', c'⟩, st'⟩ ⟨y, hy, heq⟩
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      have hyB := mem_support_sampleUnitResidue hy
      have htake : (encNat y).take (encRSAPublicKey desc.publicKey).length = encNat y :=
        List.take_of_length_le (length_encNat_le_encRSAPublicKey desc.publicKey hyB.1)
      rw [htake]
      refine ⟨rfl, ⟨List.nodup_cons.mpr ⟨hnotin, hs.1⟩, ?_, ?_⟩, rfl,
        List.mem_cons_self .., fun m hm => List.mem_cons_of_mem _ hm⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨y, hyB.1, hyB.2, rfl⟩
        · exact hs.2.1 e he
      · simp only [List.reverse_cons, List.map_append, List.map_singleton, Decoder.nat.decode_enc]
        rw [hs.2.2]
    · simp only [memoize, reprState, hlook, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_bind, PMF.pure_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
      have hyB := mem_support_sampleUnitResidue hy
      have htake : (encNat y).take (encRSAPublicKey desc.publicKey).length = encNat y :=
        List.take_of_length_le (length_encNat_le_encRSAPublicKey desc.publicKey hyB.1)
      simp only [htake, List.map_cons, Decoder.nat.decode_enc]

private theorem resolveClaimsPhase_mono (desc : RSADesc) (n : ℕ) (claims : List Claim)
    (hnodup : (claims.map Claim.message).Nodup)
    (cs : List Claim) (st : SimCache × (List ℕ × ℕ)) (hs : simRel desc st)
    (hpref : ∀ c ∈ claims, c ∈ cs ∨ c.message ∈ st.1.map Prod.fst)
    (hlt : st.2.2 < claims.length) :
    ((resolveDigestList desc cs (reprState st).1).map fun (_, finalCache) =>
        claims.all fun c =>
          verify desc.publicKey ((finalCache.lookup c.message).getD 0) c.signature)
      true ≤
      ((ProbOracleComp.runWith (omrsaOracle desc)
        (OracleComp.iterate cs.length (resolveStep (n, encRSAPublicKey desc.publicKey))
          (cs, st.1)) st.2).map fun ((_, c'), (t', inv')) =>
        omrsaAccept desc.publicKey t' inv'
          (claims.map fun c => ⟨(c'.reverse.map Prod.fst).idxOf c.message, c.signature⟩))
      true := by
  induction cs generalizing st with
  | nil =>
    simp only [List.length_nil, OracleComp.iterate_zero, ProbOracleComp.runWith_pure,
      resolveDigestList, PMF.map, PMF.pure_bind, PMF.pure_apply, Function.comp_def,
      eq_comm (a := true)]
    by_cases hacc : (claims.all fun c =>
        verify desc.publicKey (((reprState st).1.lookup c.message).getD 0) c.signature) = true
    · have hmem : ∀ c ∈ claims, c.message ∈ st.1.map Prod.fst := fun c hc =>
        (hpref c hc).resolve_left List.not_mem_nil
      have hoa := omrsaAccept_of_simRel desc claims st hs hmem hnodup hlt hacc
      simp only [hacc, hoa, ↓reduceIte, le_refl]
    · simp only [hacc, Bool.false_eq_true, ↓reduceIte, zero_le]
  | cons c cs ih =>
    rw [List.length_cons, OracleComp.iterate_succ_bind, ProbOracleComp.runWith_bind, PMF.map_bind]
    have ⟨hsupp, hstep⟩ := resolveStep_sim desc n c cs st hs
    have hL : ((resolveDigestList desc (c :: cs) (reprState st).1).map fun (_, finalCache) =>
        claims.all fun d =>
          verify desc.publicKey ((finalCache.lookup d.message).getD 0) d.signature) =
        ((memoize (fun _ => sampleUnitResidue desc) c.message (reprState st).1).map Prod.snd).bind
          fun c₁ => (resolveDigestList desc cs c₁).map fun (_, finalCache) =>
            claims.all fun d =>
              verify desc.publicKey ((finalCache.lookup d.message).getD 0) d.signature := by
      simp [resolveDigestList, PMF.map_bind, PMF.bind_map, Function.comp_def]
    rw [hL, ← hstep, PMF.bind_map]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun x hx => ?_
    obtain ⟨hrem, hs', hinv', hcMem, hmono⟩ := hsupp x hx
    rcases x with ⟨⟨rem, c'⟩, t', inv'⟩
    dsimp only at hrem hs' hinv' hcMem hmono ⊢
    have hpref' : ∀ d ∈ claims, d ∈ cs ∨ d.message ∈ c'.map Prod.fst := fun d hd =>
      (hpref d hd).elim
        (fun hdc => (List.mem_cons.mp hdc).elim (fun h => Or.inr (h ▸ hcMem)) Or.inl)
        (fun hm => Or.inr (hmono _ hm))
    have ihx := ih (c', t', inv') hs' hpref' (hinv'.symm ▸ hlt)
    dsimp only at ihx
    rw [hrem]
    exact ihx

private theorem omufExperiment_le_omrsaExperiment (desc : RSADesc) (A : OMUFAdversary) (n : ℕ) :
    (omufExperiment desc A n) true ≤ (omrsaExperiment desc (omufToOMRSA A) n) true := by
  let pkBits := encRSAPublicKey desc.publicKey
  let mu := ProbOracleComp.runWith (omrsaSimOracle desc n) (A n pkBits) ([], ([], 0))
  have hsim0 : simRel desc ([], ([], 0)) :=
    ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil, rfl⟩
  have hmap := ProbOracleComp.runWith_map_state_of_invariant (omrsaSimOracle desc n)
    (omufOracle desc) reprState (simRel desc) (simStep_preserves_simRel desc n)
    (omrsaSimOracle_commutes desc n) (A n pkBits) ([], ([], 0)) hsim0
  have hPhase1 : ProbOracleComp.runWith (omrsaOracle desc) (runSimPhase A (n, pkBits)) ([], 0) =
      mu.map fun (a, b, c) => ((a, b), c) :=
    ProbOracleComp.runWith_run_interpret _ _ (A n pkBits) [] ([], 0)
  have huf : omufExperiment desc A n = mu.bind fun (claims, st) =>
      if (claims.map Claim.message).Nodup ∧ (reprState st).2 < claims.length then
        (omufVerifyClaims desc claims (reprState st).1).map Prod.fst
      else PMF.pure false := by
    dsimp only [omufExperiment]
    dsimp only [pkBits, reprState] at hmap
    rw [List.map_nil] at hmap
    rw [Probability.PMF.monad_bind_eq_bind, ← hmap, PMF.bind_map]
    rfl
  have hrsa : omrsaExperiment desc (omufToOMRSA A) n = mu.bind fun (claims, st) =>
      (ProbOracleComp.runWith (omrsaOracle desc)
        (resolveClaimsPhase (n, pkBits) (claims, st.1)) st.2).map fun ((_, c'), (t', inv')) =>
          omrsaAccept desc.publicKey t' inv'
            (claims.map fun c => ⟨(c'.reverse.map Prod.fst).idxOf c.message, c.signature⟩) := by
    dsimp only [omrsaExperiment, omufToOMRSA]
    rw [ProbOracleComp.runWith_bind, Probability.PMF.monad_bind_eq_bind]
    dsimp only [pkBits] at hPhase1
    rw [hPhase1, PMF.bind_map, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support mu _ _ fun x _ => ?_
    rcases x with ⟨claims, st⟩
    dsimp only [pkBits]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def]
  rw [huf, hrsa]
  refine Probability.PMF.bind_apply_mono_on_support mu true fun x hst => ?_
  rcases x with ⟨claims, st⟩
  dsimp only
  have hs : simRel desc st :=
    ProbOracleComp.runWith_invariant (omrsaSimOracle desc n) (simRel desc)
      (simStep_preserves_simRel desc n) (A n pkBits) ([], ([], 0)) hsim0 claims st hst
  split_ifs with hcond
  · have hnodupCache : ((reprState st).1.map Prod.fst).Nodup := by
      simpa [reprState, List.map_map, Function.comp_def] using hs.1
    rw [omufVerifyClaims_eq_resolveDigestList desc claims (reprState st).1 hnodupCache]
    exact resolveClaimsPhase_mono desc n claims hcond.1 claims st hs
      (fun c hc => Or.inl hc) hcond.2
  · simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]

/-- **Per-parameter one-more security reduction bound:** at every security parameter `n`, the
success probability of `A` in `omufGame` is at most that of `omufToOMRSA A` in `omrsaGame`. -/
theorem succProbability_omufGame_le (gen : RSAGen) (A : OMUFAdversary) (n : ℕ) :
    Game.succProbability (omufGame gen A n) ≤
      Game.succProbability (omrsaGame gen (omufToOMRSA A) n) := by
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  exact Probability.PMF.bind_apply_mono_on_support (gen n) true fun desc _ =>
    omufExperiment_le_omrsaExperiment desc A n

/-- Chosen-target one-more RSA inversion hardness (`OMRSAHard`) implies adaptive one-more
unforgeability (`OMUFSecure`) of FDH Chaum blind RSA in the random oracle model. -/
theorem OMRSAHard.omufSecure {gen : RSAGen} (h : OMRSAHard gen) : OMUFSecure gen :=
  fun A hA =>
    negligible_of_le (h (omufToOMRSA A) (isOraclePPT_omufToOMRSA hA))
      (succProbability_omufGame_le gen A)

end Cslib.Crypto.ChaumBlindRSA
