/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import CslibFrontier.Crypto.Protocols.MPC.Malicious
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# `(F_CT, F_Com, F_ZK, Ω)`-Hybrid Model for the Malicious GMW Compiler

This module builds the `(F_CT, F_Com, F_ZK, Ω)`-hybrid execution model for compiling semi-honest
`m`-party protocols (`Cslib.Crypto.Protocols.MPC.Protocol`) toward malicious security with abort
(`Cslib.Crypto.Protocols.MPC.Malicious`), as an intermediate hybrid-model step
motivated by [GoldreichMicaliWigderson1987] and [Goldreich2004]:

1. **Malicious-with-abort interface helpers (reusing `MPC.Malicious`)**: `patchInput`,
   `patchOptInput_some_patchInput`, `OptAgreesOnSome`, `maliciousAdvantage`,
   `PerfectMaliciousSecureWithAbort`, `StatisticallyMaliciousSecureWithAbort`, and
   `StatisticallySemiHonestPrivate`.
2. **Four ideal hybrid functionalities (`F_Com`, `F_CT`, `F_ZK`, `Ω`)**:
   - `F_Com` (`FComState`, `fComCommit`, `fComOpen`): binding, extractable input commitment.
   - `F_CT` (`FCTState`, `fCTSample`, `fCTVerify`): augmented coin-tossing giving each party `i`
     an honest random tape drawn from `proto.sampleCoins i`.
   - `F_ZK` (`FZKRelation`, `fZKProveVerify`): ideal zero-knowledge proof for the GMW
     next-message / next-oracle-query relation `R_GMW`.
   - `Ω`: the underlying `k`-ary ideal oracle `MultiOracleWorld spec` from `MPC.Basic`.
3. **The GMW Compiler (`CompiledProtocol`, `gmwCompile`) and active executions**:
   - `gmwCompile`: wraps any `m`-party `Protocol m spec sc In Coins Out` into its 3-phase
     `(F_CT, F_Com, F_ZK, Ω)`-hybrid execution (`realHybridExec`).
   - `realHybridExecNoCT`: the variant omitting `F_CT` (allowing corrupted parties to choose
     biased coins while proving honest steps via `F_ZK`), used to witness `F_CT` necessity.
   - `uncompiledRealExec`: active execution in the `Ω`-only hybrid model (without
     `F_Com`, `F_CT`, `F_ZK`), used for the active separation theorem.

## Scope

* Reuses `OptFunctionality`, `patchOptInput`, `ExecutionOutcome`, `AbortSimulator`, and
  `idealWithAbort` directly from `Cslib.Crypto.Protocols.MPC.Malicious`.
* Models idealized `F_Com`, `F_CT`, and `F_ZK` directly as `PMF`/predicate transitions without
  instantiating them from oblivious transfer (`ot14Spec`) or certifying polynomial-time simulator
  execution (`isPPT`); full OT-hybrid completeness remains open.
* Citations to [GoldreichMicaliWigderson1987] rest on DOI bibliographic metadata only; internal
  section or theorem numbers of the conference proceedings are not claimed.

## References

* O. Goldreich, S. Micali, and A. Wigderson, *How to play ANY mental game*, Proceedings of the
  19th Annual ACM Symposium on Theory of Computing (STOC '87), pp. 218–229, ACM (1987),
  doi:10.1145/28395.28420 [GoldreichMicaliWigderson1987].
* O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge University
  Press (2004), doi:10.1017/CBO9780511721656 [Goldreich2004].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.MaliciousGMW

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Malicious
open Cslib.Probability
open scoped ENNReal NNReal

universe u

/-! ### Functionalities with refusal inputs (`⊥`) and hybrid execution helpers -/

/-- Agreement of an `OptFunctionality` with a total `MPC.Functionality` whenever every party
supplies a non-`⊥` input `some (x i)`. -/
@[expose] def OptAgreesOnSome {m : ℕ} {In Out : Fin m → Type}
    (fOpt : OptFunctionality (Fin m) In Out) (f : Functionality m In Out) : Prop :=
  ∀ x : ∀ i, In i, fOpt (fun i => some (x i)) = ProbComp.eval (f x)

/-- `OptFunctionality.ofTotalFunctionality defaultIn f` agrees with `f` on all-`some` input
profiles. -/
theorem optAgreesOnSome_ofTotalFunctionality {m : ℕ} {In Out : Fin m → Type}
    (defaultIn : ∀ i, In i) (f : Functionality m In Out) :
    OptAgreesOnSome (OptFunctionality.ofTotalFunctionality defaultIn f) f :=
  fun _ => rfl

/-- Replace the total inputs of coalition `C` with effective inputs `t'C`, keeping every honest
party `i ∉ C`'s true input `t i`. -/
@[expose] def patchInput {ι : Type u} {In : ι → Type u} [DecidableEq ι]
    (C : Finset ι) (t : ∀ i, In i) (t'C : (i : C) → In i.val) : ∀ i, In i :=
  fun i => if h : i ∈ C then t'C ⟨i, h⟩ else t i

@[simp]
theorem patchInput_mem {ι : Type u} {In : ι → Type u} [DecidableEq ι]
    (C : Finset ι) (t : ∀ i, In i) (t'C : (i : C) → In i.val) {i : ι} (hi : i ∈ C) :
    patchInput C t t'C i = t'C ⟨i, hi⟩ := by
  simp [patchInput, hi]

@[simp]
theorem patchInput_notMem {ι : Type u} {In : ι → Type u} [DecidableEq ι]
    (C : Finset ι) (t : ∀ i, In i) (t'C : (i : C) → In i.val) {i : ι} (hi : i ∉ C) :
    patchInput C t t'C i = t i := by
  simp [patchInput, hi]

@[simp]
theorem restrict_patchInput {ι : Type u} {In : ι → Type u} [DecidableEq ι]
    (C : Finset ι) (t : ∀ i, In i) (t'C : (i : C) → In i.val) :
    C.restrict (patchInput C t t'C) = t'C := by
  funext i
  exact patchInput_mem C t t'C i.property

@[simp]
theorem patchInput_restrict {ι : Type u} {In : ι → Type u} [DecidableEq ι]
    (C : Finset ι) (t : ∀ i, In i) :
    patchInput C t (C.restrict t) = t := by
  funext i
  by_cases hi : i ∈ C <;> simp [patchInput, hi]

@[simp]
theorem patchOptInput_some_patchInput {ι : Type u} {In : ι → Type u} [DecidableEq ι]
    (C : Finset ι) (t : ∀ i, In i) (t'C : (i : C) → In i.val) :
    patchOptInput C t (fun i => some (t'C i)) = fun i => some (patchInput C t t'C i) := by
  funext i
  by_cases hi : i ∈ C <;> simp [patchOptInput, patchInput, hi]

/-- Concrete distinguishing advantage of a randomized Boolean distinguisher `D` between two
distributions over `ExecutionOutcome`. -/
@[expose] noncomputable def maliciousAdvantage {ι : Type u} {Out : ι → Type u}
    {C : Finset ι} {AdvOut : Type u}
    (realDist idealDist : PMF (ExecutionOutcome ι Out C AdvOut))
    (D : ExecutionOutcome ι Out C AdvOut → Game) : ℝ≥0 :=
  Game.advantage (realDist.bind D) (idealDist.bind D)

/-- Statistical semi-honest privacy with error `ε : ℝ≥0∞` for all static coalitions `I`:
generalizes `PerfectSemiHonestPrivate` from exact equality to `CloseTo ... ε`. -/
@[expose] def StatisticallySemiHonestPrivate {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : Functionality m In Out)
    (S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I) (ε : ℝ≥0∞) : Prop :=
  ∀ (I : Finset (Fin m)) (x : (i : Fin m) → In i),
    CloseTo (proto.realJoint W I x) (ProbComp.eval (idealJoint f I (S I) x)) ε

/-- Threshold (`t`-private) statistical semi-honest privacy with error `ε : ℝ≥0∞`. -/
@[expose] def StatisticallySemiHonestPrivateLe {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type} (t : ℕ)
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : Functionality m In Out)
    (S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I) (ε : ℝ≥0∞) : Prop :=
  ∀ (I : Finset (Fin m)), I.card ≤ t → ∀ (x : (i : Fin m) → In i),
    CloseTo (proto.realJoint W I x) (ProbComp.eval (idealJoint f I (S I) x)) ε

/-- Perfect semi-honest privacy implies `0`-statistical semi-honest privacy. -/
theorem PerfectSemiHonestPrivate.statisticallyPrivate {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    {proto : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : Functionality m In Out}
    {S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I}
    (h : PerfectSemiHonestPrivate proto W f S) :
    StatisticallySemiHonestPrivate proto W f S 0 :=
  fun I x => by rw [h I x]; exact CloseTo.refl _

/-- Threshold perfect semi-honest privacy implies threshold `0`-statistical privacy. -/
theorem PerfectSemiHonestPrivateLe.statisticallyPrivateLe {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type} {t : ℕ}
    {proto : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : Functionality m In Out}
    {S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I}
    (h : PerfectSemiHonestPrivateLe t proto W f S) :
    StatisticallySemiHonestPrivateLe t proto W f S 0 :=
  fun I hI x => by rw [h I hI x]; exact CloseTo.refl _

/-! ### Four Ideal Hybrid Functionalities (`F_Com`, `F_CT`, `F_ZK`, `Ω`) -/

/-- State of the ideal input-commitment functionality `F_Com`: stores the committed input
(or `none` on refusal) for every party `i : Fin m`. -/
@[ext] structure FComState (m : ℕ) (In : Fin m → Type) where
  /-- Committed input ledger indexed by party `i : Fin m`. -/
  committed : (i : Fin m) → Option (In i)

/-- Phase-1 `F_Com.commit` operation: honest parties `i ∉ C` commit their true inputs `x i`,
while corrupted parties `i ∈ C` commit the adversary's chosen `comC i : Option (In i)`. -/
@[expose] def fComCommit {m : ℕ} {In : Fin m → Type} (C : Finset (Fin m))
    (x : (i : Fin m) → In i) (comC : (i : C) → Option (In i.val)) : FComState m In :=
  ⟨patchOptInput C x comC⟩

/-- `F_Com.open` predicate: witness `wx` validly opens party `i`'s commitment in `st`. -/
@[expose] def fComOpen {m : ℕ} {In : Fin m → Type} (st : FComState m In)
    (i : Fin m) (wx : In i) : Prop :=
  st.committed i = some wx

/-- Ideal `F_Com` is perfectly binding: any two valid openings for party `i` are equal. -/
theorem fCom_binding {m : ℕ} {In : Fin m → Type} {st : FComState m In} {i : Fin m}
    {w₁ w₂ : In i} (h₁ : fComOpen st i w₁) (h₂ : fComOpen st i w₂) : w₁ = w₂ :=
  Option.some.inj (h₁.symm.trans h₂)

/-- State of the ideal augmented coin-tossing functionality `F_CT`: stores the committed
independent random tape `tapes i : Coins i` generated for each party `i : Fin m`. -/
@[ext] structure FCTState (m : ℕ) (Coins : Fin m → Type) where
  /-- Committed coin-tape ledger indexed by party `i : Fin m`. -/
  tapes : (i : Fin m) → Coins i

/-- Phase-2 `F_CT` sampler: independently draws each party `i`'s random tape from
`proto.sampleCoins i`, delivering `tapes i` privately to party `i` and locking it in `FCTState`. -/
@[expose] noncomputable def fCTSample {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out) :
    PMF (FCTState m Coins) :=
  (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map FCTState.mk

/-- `F_CT` verification predicate: witness `wr` matches party `i`'s committed coin tape. -/
@[expose] def fCTVerify {m : ℕ} {Coins : Fin m → Type} (st : FCTState m Coins)
    (i : Fin m) (wr : Coins i) : Prop :=
  st.tapes i = wr

/-- The GMW next-message / next-oracle-query NP relation `R_GMW` verified by ideal `F_ZK`:
given the commitment ledgers `(comX, comR)`, party `i`, state reconstructor `recon_i`
mapping `(input, coins)` to party `i`'s local state along the received transcript prefix,
deterministic protocol step function `nextFn`, candidate payload `val`, and prover witness
`(wx, wr)`, checks that `wx` opens `F_Com`, `wr` matches `F_CT`, and `nextFn (recon_i wx wr) = val`.
-/
@[expose] def FZKRelation {m : ℕ} {In Coins : Fin m → Type} {StateI Val : Type}
    (comX : FComState m In) (comR : FCTState m Coins) (i : Fin m)
    (recon : In i → Coins i → StateI) (nextFn : StateI → Val)
    (val : Val) (wx : In i) (wr : Coins i) : Prop :=
  fComOpen comX i wx ∧ fCTVerify comR i wr ∧ nextFn (recon wx wr) = val

/-- Ideal `F_ZK` proof-verification outcome (`Bool`) for `FZKRelation`, returning `true` iff the
prover's submitted `(val, wx, wr)` satisfies `R_GMW` with respect to `(comX, comR)`. -/
@[expose] noncomputable def fZKProveVerify {m : ℕ} {In Coins : Fin m → Type} {StateI Val : Type}
    (comX : FComState m In) (comR : FCTState m Coins) (i : Fin m)
    (recon : In i → Coins i → StateI) (nextFn : StateI → Val)
    (val : Val) (wx : In i) (wr : Coins i) : Bool :=
  @decide (FZKRelation comX comR i recon nextFn val wx wr) (Classical.propDecidable _)

/-- Characterization of ideal `F_ZK` acceptance. -/
theorem fZKProveVerify_eq_true_iff {m : ℕ} {In Coins : Fin m → Type} {StateI Val : Type}
    (comX : FComState m In) (comR : FCTState m Coins) (i : Fin m)
    (recon : In i → Coins i → StateI) (nextFn : StateI → Val)
    (val : Val) (wx : In i) (wr : Coins i) :
    fZKProveVerify comX comR i recon nextFn val wx wr = true ↔
      FZKRelation comX comR i recon nextFn val wx wr := by
  simp [fZKProveVerify]

/-- Soundness of `F_ZK` + `F_Com` + `F_CT`: whenever `F_ZK` accepts `(val, wx, wr)` for a party
whose committed input is `x_i` and committed coin tape is `r_i`, the payload `val` MUST equal the
exact honest next-message / oracle-query output `nextFn (recon x_i r_i)`. -/
theorem fZKProveVerify_sound {m : ℕ} {In Coins : Fin m → Type} {StateI Val : Type}
    {comX : FComState m In} {comR : FCTState m Coins} {i : Fin m}
    {x_i : In i} {r_i : Coins i}
    (hx : comX.committed i = some x_i) (hr : comR.tapes i = r_i)
    {recon : In i → Coins i → StateI} {nextFn : StateI → Val}
    {val : Val} {wx : In i} {wr : Coins i}
    (hacc : fZKProveVerify comX comR i recon nextFn val wx wr = true) :
    val = nextFn (recon x_i r_i) := by
  rw [fZKProveVerify_eq_true_iff] at hacc
  rcases hacc with ⟨hopen, hct, hval⟩
  have hwx : wx = x_i := Option.some.inj (hopen.symm.trans hx)
  have hwr : wr = r_i := hct.symm.trans hr
  subst hwx
  subst hwr
  exact hval.symm

/-- Completeness of `F_ZK`: an honest prover holding `(x_i, r_i)` matching `(comX, comR)` passes
`F_ZK` with probability `1`. -/
@[simp]
theorem fZKProveVerify_honest {m : ℕ} {In Coins : Fin m → Type} {StateI Val : Type}
    {comX : FComState m In} {comR : FCTState m Coins} {i : Fin m}
    {x_i : In i} {r_i : Coins i}
    (hx : comX.committed i = some x_i) (hr : comR.tapes i = r_i)
    (recon : In i → Coins i → StateI) (nextFn : StateI → Val) :
    fZKProveVerify comX comR i recon nextFn (nextFn (recon x_i r_i)) x_i r_i = true := by
  rw [fZKProveVerify_eq_true_iff]
  exact ⟨hx, hr, rfl⟩

/-- Local `F_ZK` check using only party `i`'s committed input `x_i` and committed coin tape `r_i`
(used identically by both the real hybrid execution and the simulator on `i ∈ C`). -/
@[expose] noncomputable def fZKCheckLocal {InI CoinsI StateI Val : Type}
    (x_i : InI) (r_i : CoinsI) (recon : InI → CoinsI → StateI) (nextFn : StateI → Val)
    (val : Val) (wx : InI) (wr : CoinsI) : Bool :=
  @decide (wx = x_i ∧ wr = r_i ∧ nextFn (recon wx wr) = val) (Classical.propDecidable _)

/-- Agreement of `fZKProveVerify` with `fZKCheckLocal` once `comX.committed i = some x_i` and
`comR.tapes i = r_i`. -/
theorem fZKProveVerify_eq_local {m : ℕ} {In Coins : Fin m → Type} {StateI Val : Type}
    {comX : FComState m In} {comR : FCTState m Coins} {i : Fin m}
    {x_i : In i} {r_i : Coins i}
    (hx : comX.committed i = some x_i) (hr : comR.tapes i = r_i)
    (recon : In i → Coins i → StateI) (nextFn : StateI → Val)
    (val : Val) (wx : In i) (wr : Coins i) :
    fZKProveVerify comX comR i recon nextFn val wx wr =
      fZKCheckLocal x_i r_i recon nextFn val wx wr := by
  classical
  simp only [fZKProveVerify, fZKCheckLocal]
  exact decide_eq_decide.mpr
    ⟨fun ⟨h1, h2, h3⟩ => ⟨Option.some.inj (h1.symm.trans hx), h2.symm.trans hr, h3⟩,
     fun ⟨h1, h2, h3⟩ => ⟨h1 ▸ hx, h2 ▸ hr, h3⟩⟩

/-! ### The GMW Compiler (`gmwCompile`) and Active Adversary Interface -/

/-- A protocol compiled by the GMW compiler into the `(F_CT, F_Com, F_ZK, Ω)`-hybrid model.
Retains the underlying semi-honest `Protocol` whose coin samplers, schedule, and deterministic
next-message / oracle-query steps govern Phases 1–3. -/
structure CompiledProtocol (m : ℕ) (spec : MultiOracleSpec) (sc : Schedule m spec)
    (In Coins Out : Fin m → Type) where
  /-- The underlying semi-honest `m`-party protocol `Π`. -/
  base : Protocol m spec sc In Coins Out

/-- **The GMW Compiler (`gmwCompile`)** (Goldreich–Micali–Wigderson STOC '87):
transforms any semi-honest `m`-party protocol `Π` over `(spec, sc)` into the 3-phase compiled
protocol in the `(F_CT, F_Com, F_ZK, Ω)`-hybrid model:
1. Input commitment via `F_Com`;
2. Augmented coin-tossing via `F_CT`;
3. Round-by-round emulation of `Π.steps` with per-message / per-oracle-query `F_ZK` consistency
   proofs, aborting immediately on any failed proof or `⊥`. -/
@[expose] def gmwCompile {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out) :
    CompiledProtocol m spec sc In Coins Out :=
  ⟨proto⟩

/-- Interactive malicious adversary strategy for Phase 3 of `gmwCompile proto` along schedule `sc`
with corrupted coalition `C`, starting from internal state `St` and emitting `AdvOut`.
At each round, the adversary may abort (`cont i = false` or `none`), or submit any candidate
message / oracle query paired with any prover witness `(wx, wr)` to `F_ZK`. -/
inductive RoundStrategy {m : ℕ} {spec : MultiOracleSpec} (In Coins : Fin m → Type)
    (C : Finset (Fin m)) (AdvOut : Type) : Schedule m spec → Type → Type 1 where
  /-- End of interaction: adversary chooses per-corrupted-party completion flags and `AdvOut`. -/
  | done {St : Type}
      (finish : St → PMF (((i : C) → Bool) × AdvOut)) :
      RoundStrategy In Coins C AdvOut [] St
  /-- Point-to-point message round `sender → receiver`: adversary submits continuation flags
  `cont : (i : C) → Bool` and, if `sender ∈ C`, an optional `(msg, wx, wr)` to `F_ZK`. If any
  flag is `false`, submission is `none`, or `F_ZK` rejects, `onAbort` produces `AdvOut`;
  otherwise `recv` observes `C`'s received record and continues with `next`. -/
  | message {St StMid StNext : Type} {sender receiver : Fin m} {Msg : Type}
      {sc : Schedule m spec}
      (act : St →
        PMF (((i : C) → Bool) ×
          ((sender ∈ C) → Option (Msg × In sender × Coins sender)) × StMid))
      (onAbort : StMid → PMF AdvOut)
      (recv : StMid →
        ((i : C) → (Round.message (spec := spec) sender receiver Msg).Received i.val) →
        PMF StNext)
      (next : RoundStrategy In Coins C AdvOut sc StNext) :
      RoundStrategy In Coins C AdvOut (.message sender receiver Msg :: sc) St
  /-- Joint `k`-ary oracle round `op` on `parties`: adversary submits continuation flags and, for
  each corrupted participating slot `parties s ∈ C`, an optional `(q_s, wx, wr)` to `F_ZK`. If
  all checks pass, `Ω` executes and `recv` observes `C`'s oracle answers. -/
  | oracle {St StMid StNext : Type} {op : spec.Op}
      {parties : Fin (spec.arity op) ↪ Fin m} {sc : Schedule m spec}
      (act : St →
        PMF (((i : C) → Bool) ×
          ((s : Fin (spec.arity op)) → (parties s ∈ C) →
            Option (spec.Query op s × In (parties s) × Coins (parties s))) × StMid))
      (onAbort : StMid → PMF AdvOut)
      (recv : StMid → ((i : C) → (Round.oracle op parties).Received i.val) → PMF StNext)
      (next : RoundStrategy In Coins C AdvOut sc StNext) :
      RoundStrategy In Coins C AdvOut (.oracle op parties :: sc) St

/-- Full active (malicious) adversary controlling static coalition `C` against
`gmwCompile proto` in the `(F_CT, F_Com, F_ZK, Ω)`-hybrid model. -/
structure ActiveAdversary {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (C : Finset (Fin m)) (AdvOut : Type) where
  /-- State carried out of Phase 1 (`F_Com`). -/
  State1 : Type
  /-- State carried out of Phase 2 (`F_CT`) into Phase 3. -/
  State2 : Type
  /-- Phase 1 (`F_Com`): given `C`'s true inputs, choose commitments `Option (In i)` and state. -/
  phase1Commit : ((i : C) → In i.val) → PMF (((i : C) → Option (In i.val)) × State1)
  /-- Finalizer if Phase 1 aborts (some `i ∈ C` committed `none`). -/
  onAbort1 : State1 → PMF AdvOut
  /-- Phase 2 (`F_CT`): after seeing `C`'s uniform coins `r_C`, choose continue flags and state. -/
  phase2CoinToss : State1 → ((i : C) → Coins i.val) → PMF (((i : C) → Bool) × State2)
  /-- Finalizer if Phase 2 aborts (some `i ∈ C` refused `F_CT`). -/
  onAbort2 : State2 → PMF AdvOut
  /-- Phase 3: interactive round strategy across `sc` with `F_ZK` proof submissions. -/
  phase3 : RoundStrategy In Coins C AdvOut sc State2

/-- Check that every party in `C` returned `true`. -/
@[expose] def allCorruptTrue {m : ℕ} (C : Finset (Fin m)) (flags : (i : C) → Bool) : Bool :=
  decide (∀ i : C, flags i = true)

@[simp]
theorem allCorruptTrue_empty {m : ℕ} (flags : (i : (∅ : Finset (Fin m))) → Bool) :
    allCorruptTrue (∅ : Finset (Fin m)) flags = true := by
  simp [allCorruptTrue]

/-- Phase-3 real execution of `steps` in the `(F_CT, F_Com, F_ZK, Ω)`-hybrid model once Phase 1
(`F_Com`) locked `comX` and Phase 2 (`F_CT`) locked `comR`. -/
@[expose] noncomputable def realSteps {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {sc : Schedule m spec}
    {C : Finset (Fin m)} {AdvOut StA : Type}
    (steps : Steps State Out sc) (W : MultiOracleWorld spec)
    (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (strat : RoundStrategy In Coins C AdvOut sc StA) (stA : StA) :
    PMF (ExecutionOutcome (Fin m) Out C AdvOut) :=
  match steps, strat with
  | .done output, .done finish =>
    (finish stA).map fun ⟨finOk, a⟩ =>
      let ok := allCorruptTrue C finOk
      ⟨fun i _ => if ok then some (output i (recon i (comX i) (comR i))) else none, a⟩
  | .message (sender := sender) send next, .message act onAbort recvA nextStrat =>
    (act stA).bind fun ⟨cont, cand, stMid⟩ =>
      let comXSt : FComState m In := ⟨fun i => some (comX i)⟩
      let comRSt : FCTState m Coins := ⟨comR⟩
      let msgCheck : Option _ :=
        if allCorruptTrue C cont then
          if hs : sender ∈ C then
            match cand hs with
            | none => none
            | some (msg, wx, wr) =>
              if fZKProveVerify comXSt comRSt sender (recon sender) send msg wx wr then
                some msg
              else none
          else some (send (recon sender (comX sender) (comR sender)))
        else none
      match msgCheck with
      | none => (onAbort stMid).map fun a => ⟨fun _ _ => none, a⟩
      | some msg =>
        let r_head := Round.deliverMessage (spec := spec) (sender := sender) msg
        (recvA stMid (fun i => r_head i.val)).bind fun stNext =>
          realSteps next W comX comR (fun i xi ri => (recon i xi ri, r_head i)) nextStrat stNext
  | .oracle (op := op) (parties := parties) query next, .oracle act onAbort recvA nextStrat =>
    (act stA).bind fun ⟨cont, cand, stMid⟩ =>
      let comXSt : FComState m In := ⟨fun i => some (comX i)⟩
      let comRSt : FCTState m Coins := ⟨comR⟩
      let slotCheck (s : Fin (spec.arity op)) : Option (spec.Query op s) :=
        if hs : parties s ∈ C then
          match cand s hs with
          | none => none
          | some (q, wx, wr) =>
            if fZKProveVerify comXSt comRSt (parties s) (recon (parties s)) (query s) q wx wr then
              some q
            else none
        else some (query s (recon (parties s) (comX (parties s)) (comR (parties s))))
      if hall : allCorruptTrue C cont = true ∧ ∀ s, (slotCheck s).isSome then
        let queries : (s : Fin (spec.arity op)) → spec.Query op s :=
          fun s => (slotCheck s).get (hall.2 s)
        (ProbComp.eval (W op queries)).bind fun ans =>
          let r_head := Round.deliverOracle parties ans
          (recvA stMid (fun i => r_head i.val)).bind fun stNext =>
            realSteps next W comX comR (fun i xi ri => (recon i xi ri, r_head i)) nextStrat stNext
      else
        (onAbort stMid).map fun a => ⟨fun _ _ => none, a⟩

@[simp]
theorem realSteps_done {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {C : Finset (Fin m)} {AdvOut StA : Type}
    (output : (i : Fin m) → State i → Out i) (W : MultiOracleWorld spec)
    (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (finish : StA → PMF (((i : C) → Bool) × AdvOut)) (stA : StA) :
    realSteps (Steps.done (spec := spec) output) W comX comR recon
        (RoundStrategy.done finish) stA =
      (finish stA).map fun ⟨finOk, a⟩ =>
        let ok := allCorruptTrue C finOk
        ⟨fun i _ => if ok then some (output i (recon i (comX i) (comR i))) else none, a⟩ := rfl

@[simp]
theorem realSteps_message {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {sender receiver : Fin m} {Msg : Type}
    {sc : Schedule m spec} {C : Finset (Fin m)} {AdvOut StA StMid StNext : Type}
    (send : State sender → Msg)
    (next :
      Steps (fun i => State i × (Round.message (spec := spec) sender receiver Msg).Received i)
        Out sc)
    (W : MultiOracleWorld spec)
    (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (act : StA →
      PMF (((i : C) → Bool) ×
        ((sender ∈ C) → Option (Msg × In sender × Coins sender)) × StMid))
    (onAbort : StMid → PMF AdvOut)
    (recvA : StMid →
      ((i : C) → (Round.message (spec := spec) sender receiver Msg).Received i.val) → PMF StNext)
    (nextStrat : RoundStrategy In Coins C AdvOut sc StNext) (stA : StA) :
    realSteps (Steps.message send next) W comX comR recon
        (RoundStrategy.message act onAbort recvA nextStrat) stA =
      (act stA).bind fun ⟨cont, cand, stMid⟩ =>
        let comXSt : FComState m In := ⟨fun i => some (comX i)⟩
        let comRSt : FCTState m Coins := ⟨comR⟩
        let msgCheck : Option Msg :=
          if allCorruptTrue C cont then
            if hs : sender ∈ C then
              match cand hs with
              | none => none
              | some (msg, wx, wr) =>
                if fZKProveVerify comXSt comRSt sender (recon sender) send msg wx wr then
                  some msg
                else none
            else some (send (recon sender (comX sender) (comR sender)))
          else none
        match msgCheck with
        | none => (onAbort stMid).map fun a => ⟨fun _ _ => none, a⟩
        | some msg =>
          let r_head := Round.deliverMessage (spec := spec) (sender := sender) msg
          (recvA stMid (fun i => r_head i.val)).bind fun stNext =>
            realSteps next W comX comR (fun i xi ri => (recon i xi ri, r_head i))
              nextStrat stNext := rfl

@[simp]
theorem realSteps_oracle {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {op : spec.Op}
    {parties : Fin (spec.arity op) ↪ Fin m} {sc : Schedule m spec}
    {C : Finset (Fin m)} {AdvOut StA StMid StNext : Type}
    (query : (s : Fin (spec.arity op)) → State (parties s) → spec.Query op s)
    (next : Steps (fun i => State i × (Round.oracle op parties).Received i) Out sc)
    (W : MultiOracleWorld spec)
    (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (act : StA →
      PMF (((i : C) → Bool) ×
        ((s : Fin (spec.arity op)) → (parties s ∈ C) →
          Option (spec.Query op s × In (parties s) × Coins (parties s))) × StMid))
    (onAbort : StMid → PMF AdvOut)
    (recvA : StMid → ((i : C) → (Round.oracle op parties).Received i.val) → PMF StNext)
    (nextStrat : RoundStrategy In Coins C AdvOut sc StNext) (stA : StA) :
    realSteps (Steps.oracle query next) W comX comR recon
        (RoundStrategy.oracle act onAbort recvA nextStrat) stA =
      (act stA).bind fun ⟨cont, cand, stMid⟩ =>
        let comXSt : FComState m In := ⟨fun i => some (comX i)⟩
        let comRSt : FCTState m Coins := ⟨comR⟩
        let slotCheck (s : Fin (spec.arity op)) : Option (spec.Query op s) :=
          if hs : parties s ∈ C then
            match cand s hs with
            | none => none
            | some (q, wx, wr) =>
              if fZKProveVerify comXSt comRSt (parties s) (recon (parties s))
                  (query s) q wx wr then
                some q
              else none
          else some (query s (recon (parties s) (comX (parties s)) (comR (parties s))))
        if hall : allCorruptTrue C cont = true ∧ ∀ s, (slotCheck s).isSome then
          let queries : (s : Fin (spec.arity op)) → spec.Query op s :=
            fun s => (slotCheck s).get (hall.2 s)
          (ProbComp.eval (W op queries)).bind fun ans =>
            let r_head := Round.deliverOracle parties ans
            (recvA stMid (fun i => r_head i.val)).bind fun stNext =>
              realSteps next W comX comR (fun i xi ri => (recon i xi ri, r_head i))
                nextStrat stNext
        else
          (onAbort stMid).map fun a => ⟨fun _ _ => none, a⟩ := rfl

/-- Full 3-phase real execution `REAL^{F_CT, F_Com, F_ZK, Ω}_{gmwCompile proto, A}(x)` in the
`(F_CT, F_Com, F_ZK, Ω)`-hybrid model. -/
@[expose] noncomputable def realHybridExec {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (cproto : CompiledProtocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (C : Finset (Fin m)) {AdvOut : Type}
    (A : ActiveAdversary cproto.base C AdvOut) (x : (i : Fin m) → In i) :
    PMF (ExecutionOutcome (Fin m) Out C AdvOut) :=
  (A.phase1Commit (C.restrict x)).bind fun ⟨comC, st1⟩ =>
    if hcom : ∀ i : C, (comC i).isSome then
      let x'C : (i : C) → In i.val := fun i => (comC i).get (hcom i)
      let x' : (i : Fin m) → In i := patchInput C x x'C
      (fCTSample cproto.base).bind fun comR =>
        (A.phase2CoinToss st1 (fun i => comR.tapes i.val)).bind fun ⟨ok2, st2⟩ =>
          if allCorruptTrue C ok2 then
            realSteps cproto.base.steps W x' comR.tapes (fun _ xi ri => (xi, ri)) A.phase3 st2
          else
            (A.onAbort2 st2).map fun a => ⟨fun _ _ => none, a⟩
    else
      (A.onAbort1 st1).map fun a => ⟨fun _ _ => none, a⟩

/-- Perfect malicious-with-abort security of a compiled protocol `gmwCompile proto` in world `W`
for functionality `fOpt`: every static coalition `C` and active adversary `A` has an ideal
`AbortSimulator` matching `realHybridExec` identically. -/
@[expose] def PerfectMaliciousSecureWithAbort {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (cproto : CompiledProtocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (fOpt : OptFunctionality (Fin m) In Out) : Prop :=
  ∀ (C : Finset (Fin m)) (AdvOut : Type) (A : ActiveAdversary cproto.base C AdvOut),
    ∃ S : AbortSimulator (Fin m) In Out C AdvOut,
      ∀ x : (i : Fin m) → In i, realHybridExec cproto W C A x = idealWithAbort fOpt C S x

/-- Statistical malicious-with-abort security with error `ε : ℝ≥0∞` of a compiled protocol. -/
@[expose] def StatisticallyMaliciousSecureWithAbort {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (cproto : CompiledProtocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (fOpt : OptFunctionality (Fin m) In Out) (ε : ℝ≥0∞) : Prop :=
  ∀ (C : Finset (Fin m)) (AdvOut : Type) (A : ActiveAdversary cproto.base C AdvOut),
    ∃ S : AbortSimulator (Fin m) In Out C AdvOut,
      ∀ x : (i : Fin m) → In i,
        CloseTo (realHybridExec cproto W C A x) (idealWithAbort fOpt C S x) ε

/-! ### Canonical Honest Strategy for `gmwCompile` -/

/-- Canonical honest Phase-3 strategy for coalition `C`: maintains `(x_C, r_C, state_C)`, never
aborts, and submits honest next messages / oracle queries with valid witnesses `(x_i, r_i)`. -/
@[expose] noncomputable def honestRoundStrategy {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {sc : Schedule m spec}
    (steps : Steps State Out sc) (C : Finset (Fin m)) :
    RoundStrategy In Coins C Unit sc
      ((i : C) → In i.val × Coins i.val × State i.val) :=
  match steps with
  | .done _ =>
    .done (fun _ => PMF.pure (fun _ => true, ()))
  | .message (sender := sender) send next =>
    .message
      (fun st => PMF.pure (fun _ => true,
        fun hs =>
          let (xi, ri, si) := st ⟨sender, hs⟩
          some (send si, xi, ri),
        st))
      (fun _ => PMF.pure ())
      (fun st recvC => PMF.pure fun i =>
        let (xi, ri, si) := st i
        (xi, ri, (si, recvC i)))
      (honestRoundStrategy next C)
  | .oracle (parties := parties) query next =>
    .oracle
      (fun st => PMF.pure (fun _ => true,
        fun s hs =>
          let (xi, ri, si) := st ⟨parties s, hs⟩
          some (query s si, xi, ri),
        st))
      (fun _ => PMF.pure ())
      (fun st recvC => PMF.pure fun i =>
        let (xi, ri, si) := st i
        (xi, ri, (si, recvC i)))
      (honestRoundStrategy next C)

/-- Canonical honest adversary for `gmwCompile proto`: commits true inputs `some (x_i)` in
`F_Com`, accepts `F_CT`, and follows `honestRoundStrategy` in Phase 3 without aborting. -/
@[expose] noncomputable def honestAdversary {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (C : Finset (Fin m)) : ActiveAdversary proto C Unit where
  State1 := (i : C) → In i.val
  State2 := (i : C) → In i.val × Coins i.val × (In i.val × Coins i.val)
  phase1Commit xC := PMF.pure (fun i => some (xC i), xC)
  onAbort1 _ := PMF.pure ()
  phase2CoinToss xC rC := PMF.pure (fun _ => true, fun i => (xC i, rC i, (xC i, rC i)))
  onAbort2 _ := PMF.pure ()
  phase3 := honestRoundStrategy proto.steps C

private theorem honest_fzk_option_eq {m : ℕ} {In Coins : Fin m → Type} {StateI Val : Type}
    (C : Finset (Fin m)) (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (i : Fin m) (recon : In i → Coins i → StateI) (nextFn : StateI → Val) :
    (if _hs : i ∈ C then
      if fZKProveVerify ⟨fun j => some (comX j)⟩ ⟨comR⟩ i recon nextFn
          (nextFn (recon (comX i) (comR i))) (comX i) (comR i) then
        some (nextFn (recon (comX i) (comR i)))
      else none
    else some (nextFn (recon (comX i) (comR i)))) =
      some (nextFn (recon (comX i) (comR i))) := by
  by_cases hs : i ∈ C
  · rw [dite_eq_left hs, fZKProveVerify_honest rfl rfl]
    rfl
  · rw [dite_eq_right hs]

/-- Honest Phase-3 execution (`honestRoundStrategy`) passes every `F_ZK` proof with probability
`1`, never aborts, and matches `steps.evalWith W` on `(comX, comR)` identically. -/
theorem realSteps_honestRoundStrategy {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {sc : Schedule m spec}
    (steps : Steps State Out sc) (W : MultiOracleWorld spec) (C : Finset (Fin m))
    (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i) :
    realSteps steps W comX comR recon (honestRoundStrategy steps C)
        (fun i => (comX i.val, comR i.val, recon i.val (comX i.val) (comR i.val))) =
      (steps.evalWith W (fun i => recon i (comX i) (comR i))).map fun recv =>
        ⟨fun i _ => some (steps.outputAt i (recon i (comX i) (comR i)) (recv i)), ()⟩ := by
  induction steps with
  | done output =>
    simp [honestRoundStrategy, allCorruptTrue, Steps.outputAt]
  | message send next ih =>
    rename_i sender receiver Msg sc'
    dsimp only [honestRoundStrategy]
    rw [realSteps_message, PMF.pure_bind]
    dsimp only
    have hall : allCorruptTrue C (fun _ => true) = true := by simp [allCorruptTrue]
    rw [ite_eq_left hall, honest_fzk_option_eq C comX comR sender (recon sender) send]
    dsimp only
    rw [PMF.pure_bind, Steps.evalWith_message, PMF.map_comp]
    exact ih (fun i xi ri => (recon i xi ri,
      Round.deliverMessage (send (recon sender (comX sender) (comR sender))) i))
  | oracle query next ih =>
    rename_i op parties sc'
    dsimp only [honestRoundStrategy]
    rw [realSteps_oracle, PMF.pure_bind]
    dsimp only
    have hall : allCorruptTrue C (fun _ => true) = true := by simp [allCorruptTrue]
    have hslotEq (s : Fin (spec.arity op)) :=
      honest_fzk_option_eq C comX comR (parties s) (recon (parties s)) (query s)
    have hslot : ∀ s, (if _hs : parties s ∈ C then
        if fZKProveVerify ⟨fun j => some (comX j)⟩ ⟨comR⟩ (parties s) (recon (parties s))
            (query s) (query s (recon (parties s) (comX (parties s)) (comR (parties s))))
            (comX (parties s)) (comR (parties s)) then
          some (query s (recon (parties s) (comX (parties s)) (comR (parties s))))
        else none
      else some (query s (recon (parties s) (comX (parties s)) (comR (parties s))))).isSome :=
      fun s => by rw [hslotEq s]; rfl
    rw [dite_eq_left ⟨hall, hslot⟩]
    have hq : (fun s => Option.get _ (hslot s)) =
        fun s => query s (recon (parties s) (comX (parties s)) (comR (parties s))) := by
      funext s
      exact Option.some.inj ((Option.some_get (hslot s)).trans (hslotEq s))
    rw [hq, Steps.evalWith_oracle, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ans => ?_)
    rw [PMF.pure_bind, PMF.map_comp]
    exact ih (fun i xi ri => (recon i xi ri, Round.deliverOracle parties ans i))

/-! ### Variant Omitting `F_CT` (`(F_Com, F_ZK, Ω)`-Hybrid) -/

/-- Active adversary in the **flawed `(F_Com, F_ZK, Ω)`-hybrid compiler that omits `F_CT`**:
corrupted parties choose their OWN random tapes `r_C` in Phase 2 (instead of receiving uniform
tapes from `F_CT`) and commit them alongside `x_C`, while still proving honest execution in
Phase 3 via `F_ZK`. -/
structure ActiveAdversaryNoCT {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (C : Finset (Fin m)) (AdvOut : Type) where
  /-- State carried into Phase 3 after committing `(x'_C, r'_C)`. -/
  State : Type
  /-- Choose both effective inputs `Option (In i)` and self-chosen coin tapes `Coins i` for `C`. -/
  phase12Commit : ((i : C) → In i.val) →
    PMF (((i : C) → Option (In i.val)) × ((i : C) → Coins i.val) × State)
  /-- Finalizer if any corrupted party refuses input commitment. -/
  onAbort : State → PMF AdvOut
  /-- Phase 3: identical `F_ZK`-enforced interactive round strategy. -/
  phase3 : RoundStrategy In Coins C AdvOut sc State

/-- Real execution of the GMW compiler **without `F_CT`** (`(F_Com, F_ZK, Ω)`-hybrid only):
honest parties sample coins from `proto.sampleCoins`, whereas corrupted parties lock their
adversarially chosen coins `r'C` into the coin commitment ledger checked by `F_ZK`. -/
@[expose] noncomputable def realHybridExecNoCT {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (C : Finset (Fin m)) {AdvOut : Type} (A : ActiveAdversaryNoCT proto C AdvOut)
    (x : (i : Fin m) → In i) : PMF (ExecutionOutcome (Fin m) Out C AdvOut) :=
  (A.phase12Commit (C.restrict x)).bind fun ⟨comC, r'C, st⟩ =>
    if hcom : ∀ i : C, (comC i).isSome then
      let x'C : (i : C) → In i.val := fun i => (comC i).get (hcom i)
      let x' : (i : Fin m) → In i := patchInput C x x'C
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)).bind fun rHon =>
        let rEff : (i : Fin m) → Coins i := patchInput C rHon r'C
        realSteps proto.steps W x' rEff (fun _ xi ri => (xi, ri)) A.phase3 st
    else
      (A.onAbort st).map fun a => ⟨fun _ _ => none, a⟩

/-! ### Uncompiled Active Execution (`Ω`-Hybrid Only, Without `F_Com`/`F_CT`/`F_ZK`) -/

/-- Uncompiled active adversary strategy along schedule `sc` in the `Ω`-only hybrid model:
corrupted parties send arbitrary messages and oracle queries directly without `F_ZK` proofs. -/
inductive UncompiledRoundStrategy {m : ℕ} {spec : MultiOracleSpec}
    (C : Finset (Fin m)) (AdvOut : Type) : Schedule m spec → Type → Type 1 where
  /-- End of interaction: adversary chooses honest completion flags and emits `AdvOut`. -/
  | done {St : Type} (finish : St → PMF (((i : C) → Bool) × AdvOut)) :
      UncompiledRoundStrategy C AdvOut [] St
  /-- Point-to-point message round without `F_ZK`: corrupted sender sends any `Option Msg`. -/
  | message {St StMid StNext : Type} {sender receiver : Fin m} {Msg : Type}
      {sc : Schedule m spec}
      (act : St → PMF (((i : C) → Bool) × ((sender ∈ C) → Option Msg) × StMid))
      (onAbort : StMid → PMF AdvOut)
      (recv : StMid →
        ((i : C) → (Round.message (spec := spec) sender receiver Msg).Received i.val) →
        PMF StNext)
      (next : UncompiledRoundStrategy C AdvOut sc StNext) :
      UncompiledRoundStrategy C AdvOut (.message sender receiver Msg :: sc) St
  /-- Joint `k`-ary oracle round without `F_ZK`: corrupted slots submit any `Option Query`. -/
  | oracle {St StMid StNext : Type} {op : spec.Op}
      {parties : Fin (spec.arity op) ↪ Fin m} {sc : Schedule m spec}
      (act : St →
        PMF (((i : C) → Bool) ×
          ((s : Fin (spec.arity op)) → (parties s ∈ C) → Option (spec.Query op s)) × StMid))
      (onAbort : StMid → PMF AdvOut)
      (recv : StMid → ((i : C) → (Round.oracle op parties).Received i.val) → PMF StNext)
      (next : UncompiledRoundStrategy C AdvOut sc StNext) :
      UncompiledRoundStrategy C AdvOut (.oracle op parties :: sc) St

/-- Active adversary against an uncompiled protocol in the `Ω`-only hybrid model. -/
structure UncompiledAdversary {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (C : Finset (Fin m)) (AdvOut : Type) where
  /-- Initial adversary state type. -/
  State : Type
  /-- Initialize state from `C`'s inputs and honest-distribution coins (or arbitrary coins). -/
  init : ((i : C) → In i.val) → ((i : C) → Coins i.val) → PMF State
  /-- Unchecked interactive strategy along `sc`. -/
  strategy : UncompiledRoundStrategy C AdvOut sc State

/-- Step-by-step uncompiled active execution of `steps` in world `W` (no `F_ZK` checks). -/
@[expose] noncomputable def uncompiledSteps {m : ℕ} {spec : MultiOracleSpec}
    {State Out : Fin m → Type} {sc : Schedule m spec}
    {C : Finset (Fin m)} {AdvOut StA : Type}
    (steps : Steps State Out sc) (W : MultiOracleWorld spec)
    (st : (i : Fin m) → State i)
    (strat : UncompiledRoundStrategy C AdvOut sc StA) (stA : StA) :
    PMF (ExecutionOutcome (Fin m) Out C AdvOut) :=
  match steps, strat with
  | .done output, .done finish =>
    (finish stA).map fun ⟨finOk, a⟩ =>
      let ok := allCorruptTrue C finOk
      ⟨fun i _ => if ok then some (output i (st i)) else none, a⟩
  | .message (sender := sender) send next, .message act onAbort recvA nextStrat =>
    (act stA).bind fun ⟨cont, cand, stMid⟩ =>
      let msgOpt : Option _ :=
        if allCorruptTrue C cont then
          if hs : sender ∈ C then cand hs else some (send (st sender))
        else none
      match msgOpt with
      | none => (onAbort stMid).map fun a => ⟨fun _ _ => none, a⟩
      | some msg =>
        let r_head := Round.deliverMessage (spec := spec) (sender := sender) msg
        (recvA stMid (fun i => r_head i.val)).bind fun stNext =>
          uncompiledSteps next W (fun i => (st i, r_head i)) nextStrat stNext
  | .oracle (op := op) (parties := parties) query next, .oracle act onAbort recvA nextStrat =>
    (act stA).bind fun ⟨cont, cand, stMid⟩ =>
      let slotOpt (s : Fin (spec.arity op)) : Option (spec.Query op s) :=
        if hs : parties s ∈ C then cand s hs else some (query s (st (parties s)))
      if hall : allCorruptTrue C cont = true ∧ ∀ s, (slotOpt s).isSome then
        let queries : (s : Fin (spec.arity op)) → spec.Query op s :=
          fun s => (slotOpt s).get (hall.2 s)
        (ProbComp.eval (W op queries)).bind fun ans =>
          let r_head := Round.deliverOracle parties ans
          (recvA stMid (fun i => r_head i.val)).bind fun stNext =>
            uncompiledSteps next W (fun i => (st i, r_head i)) nextStrat stNext
      else
        (onAbort stMid).map fun a => ⟨fun _ _ => none, a⟩

@[simp]
theorem uncompiledSteps_done {m : ℕ} {spec : MultiOracleSpec}
    {State Out : Fin m → Type} {C : Finset (Fin m)} {AdvOut StA : Type}
    (output : (i : Fin m) → State i → Out i) (W : MultiOracleWorld spec)
    (st : (i : Fin m) → State i) (finish : StA → PMF (((i : C) → Bool) × AdvOut)) (stA : StA) :
    uncompiledSteps (Steps.done (spec := spec) output) W st
        (UncompiledRoundStrategy.done finish) stA =
      (finish stA).map fun ⟨finOk, a⟩ =>
        let ok := allCorruptTrue C finOk
        ⟨fun i _ => if ok then some (output i (st i)) else none, a⟩ := rfl

@[simp]
theorem uncompiledSteps_message {m : ℕ} {spec : MultiOracleSpec}
    {State Out : Fin m → Type} {sender receiver : Fin m} {Msg : Type} {sc : Schedule m spec}
    {C : Finset (Fin m)} {AdvOut StA StMid StNext : Type}
    (send : State sender → Msg)
    (next :
      Steps (fun i => State i × (Round.message (spec := spec) sender receiver Msg).Received i)
        Out sc)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i)
    (act : StA → PMF (((i : C) → Bool) × ((sender ∈ C) → Option Msg) × StMid))
    (onAbort : StMid → PMF AdvOut)
    (recvA : StMid →
      ((i : C) → (Round.message (spec := spec) sender receiver Msg).Received i.val) → PMF StNext)
    (nextStrat : UncompiledRoundStrategy C AdvOut sc StNext) (stA : StA) :
    uncompiledSteps (Steps.message send next) W st
        (UncompiledRoundStrategy.message act onAbort recvA nextStrat) stA =
      (act stA).bind fun ⟨cont, cand, stMid⟩ =>
        let msgOpt : Option Msg :=
          if allCorruptTrue C cont then
            if hs : sender ∈ C then cand hs else some (send (st sender))
          else none
        match msgOpt with
        | none => (onAbort stMid).map fun a => ⟨fun _ _ => none, a⟩
        | some msg =>
          let r_head := Round.deliverMessage (spec := spec) (sender := sender) msg
          (recvA stMid (fun i => r_head i.val)).bind fun stNext =>
            uncompiledSteps next W (fun i => (st i, r_head i)) nextStrat stNext := rfl

@[simp]
theorem uncompiledSteps_oracle {m : ℕ} {spec : MultiOracleSpec}
    {State Out : Fin m → Type} {op : spec.Op}
    {parties : Fin (spec.arity op) ↪ Fin m} {sc : Schedule m spec}
    {C : Finset (Fin m)} {AdvOut StA StMid StNext : Type}
    (query : (s : Fin (spec.arity op)) → State (parties s) → spec.Query op s)
    (next : Steps (fun i => State i × (Round.oracle op parties).Received i) Out sc)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i)
    (act : StA →
      PMF (((i : C) → Bool) ×
        ((s : Fin (spec.arity op)) → (parties s ∈ C) → Option (spec.Query op s)) × StMid))
    (onAbort : StMid → PMF AdvOut)
    (recvA : StMid → ((i : C) → (Round.oracle op parties).Received i.val) → PMF StNext)
    (nextStrat : UncompiledRoundStrategy C AdvOut sc StNext) (stA : StA) :
    uncompiledSteps (Steps.oracle query next) W st
        (UncompiledRoundStrategy.oracle act onAbort recvA nextStrat) stA =
      (act stA).bind fun ⟨cont, cand, stMid⟩ =>
        let slotOpt (s : Fin (spec.arity op)) : Option (spec.Query op s) :=
          if hs : parties s ∈ C then cand s hs else some (query s (st (parties s)))
        if hall : allCorruptTrue C cont = true ∧ ∀ s, (slotOpt s).isSome then
          let queries : (s : Fin (spec.arity op)) → spec.Query op s :=
            fun s => (slotOpt s).get (hall.2 s)
          (ProbComp.eval (W op queries)).bind fun ans =>
            let r_head := Round.deliverOracle parties ans
            (recvA stMid (fun i => r_head i.val)).bind fun stNext =>
              uncompiledSteps next W (fun i => (st i, r_head i)) nextStrat stNext
        else
          (onAbort stMid).map fun a => ⟨fun _ _ => none, a⟩ := rfl

/-- Full uncompiled active execution of `proto` in the `Ω`-only hybrid model. -/
@[expose] noncomputable def uncompiledRealExec {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (C : Finset (Fin m)) {AdvOut : Type} (A : UncompiledAdversary proto C AdvOut)
    (x : (i : Fin m) → In i) : PMF (ExecutionOutcome (Fin m) Out C AdvOut) :=
  (ProbComp.eval (OracleComp.pi proto.sampleCoins)).bind fun r =>
    (A.init (C.restrict x) (C.restrict r)).bind fun stA =>
      uncompiledSteps proto.steps W (fun i => (x i, r i)) A.strategy stA

end Cslib.Crypto.Protocols.MPC.MaliciousGMW
