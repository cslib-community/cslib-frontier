/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Scheme
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleVitH.PrefixUnpredictableZK
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSign.Salted
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# VOLE-IHAT Strong Unforgeability Interface, ROM Definition 2 Game, and Forger Reductions

Defines the oracle-aware simulation-extractability interface (`VitHExtractor`,
`VitHCandidateExtractor`, `simExtGame`, `SatisfiesSimExt`), the classical random-oracle
strengthened Definition 2 unforgeability game (`romDef2StrongGame`), and the two explicit lazy-RO
salted-UOV EUF-CMA forger reductions (`def2SaltedForger` and `def2SaltedForgerSharp`) together
with their exact `(q_S, q_H)` query-budget bounds.

Following Jonathan Katz's December 2026 MOLE working draft (*Security Definitions and Proofs for
MOLE*, IETF MOLE work with comments from Chris Patton; `[Katz2026MOLE]`) and Flamini et al.
(`eprint.iacr.org/2026/870`, `[FlaminiEtAl2026]`):

* `ExtQuery`, `VitHExtractor`, `VitHCandidateExtractor`: external `(Com, Tag, Derive)` oracle
  interface and explicit per-call query budgets for straight-line extractors and `Tag`-free
  candidate extractors.
* `ProbPrefixSim`, `simExtGame`, `SatisfiesSimExt`: executable `ProbComp` zero-knowledge simulator
  lifting directly into `VoleVitH.PrefixSim`, together with universal oracle-aware simulation
  extractability over query- and output-bounded adversaries.
* `RomDef2Adversary`, `RomDef2Budgets`, `RomDef2AdversaryBounded`, `def2PVProg`,
  `romDef2StrongGame`: the classical-ROM strengthened Definition 2 unforgeability game expressed
  directly via `VoleVitH.realPVGame` so Definition 6 (`SatisfiesPrefixUnpredictableZK`) applies
  without intermediate state-flattening layers.
* `def2SaltedForger`, `def2SaltedForgerSharp`: explicit salted-UOV forgers simulating `(Com,
  Derive, nfHon)` lazily via finite association-list caches so neither requires `[Fintype Key]` or
  `[Fintype Context]` and both lift directly to uniform oracle-PPT word-level reductions.

## Main definitions

* `Cslib.Crypto.AnonymousToken.VoleIHAT.OutputSatisfies`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.ExtQuery`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.extReply`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.ProbPrefixSim`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.VitHExtractor`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.VitHCandidateExtractor`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.VitHCandidateExtractor.toExtractor`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.SimExtQuery`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.simExtReply`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.SimExtAdversary`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.SimExtAdversaryBounded`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.simExtGame`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.SatisfiesSimExt`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.RomDef2Query`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.romDef2Reply`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.RomDef2Adversary`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.RomDef2Budgets`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.RomDef2AdversaryBounded`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.VoleOracleTables`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.sampleVoleOracles`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.redeemRelBool`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.def2AcceptStrongList`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.def2PVProg`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.romDef2StrongGame`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.Def2ForgerState`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.def2SaltedForger`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.def2SaltedForgerSharp`.

## Main results

* `Cslib.Crypto.AnonymousToken.VoleIHAT.OutputSatisfies.of_mem_support_runWith`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.isCostBounded_bind_of_outputSatisfies`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.redeemRelBool_eq_true_iff`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.eval_sampleVoleOracles_eq`.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.VoleIHAT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.AnonymousToken.VoleVitH
open scoped ENNReal NNReal

/-! ### Pathwise Output Predicates and Cost Combinators -/

section OutputBounds

/-- Pathwise output predicate: every terminal output `a` on any execution path of `p` satisfies
`P a`. -/
def OutputSatisfies {Q α : Type} {R : Q → Type} (P : α → Prop) :
    ProbOracleComp R α → Prop
  | .pure a => P a
  | .liftBind _ cont => ∀ r, OutputSatisfies P (cont r)

/-- Any output in the support of `ProbOracleComp.runWith h p s` satisfies `P` when
`OutputSatisfies P p`. -/
theorem OutputSatisfies.of_mem_support_runWith {Q α S : Type} {R : Q → Type} {P : α → Prop}
    {h : (q : Q) → S → PMF (R q × S)} {p : ProbOracleComp R α} (hp : OutputSatisfies P p)
    {s s' : S} {a : α} (hmem : (a, s') ∈ (ProbOracleComp.runWith h p s).support) :
    P a := by
  induction p generalizing s with
  | pure x =>
    have hp' : ProbOracleComp.runWith h (.pure x) s = PMF.pure (x, s) :=
      ProbOracleComp.runWith_pure h x s
    rw [hp', PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact hmem.1 ▸ hp
  | liftBind op cont ih =>
    rcases op with k | q
    · have hstep : ProbOracleComp.runWith h (.liftBind (.inl k) cont) s =
          (ProbComp.eval (ProbComp.unifFin k)).bind fun x =>
            ProbOracleComp.runWith h (cont x) s :=
        ProbOracleComp.runWith_sample_bind h (ProbComp.unifFin k) cont s
      rw [hstep, PMF.mem_support_bind_iff] at hmem
      obtain ⟨x, _, hx⟩ := hmem
      exact ih x (hp x) hx
    · have hstep : ProbOracleComp.runWith h (.liftBind (.inr q) cont) s =
          (h q s).bind fun x => ProbOracleComp.runWith h (cont x.1) x.2 := by
        change ProbOracleComp.runWith h (ProbOracleComp.query q >>= cont) s = _
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      rw [hstep, PMF.mem_support_bind_iff] at hmem
      obtain ⟨⟨r, _⟩, _, hr⟩ := hmem
      exact ih r (hp r) hr

/-- Sequential cost bound using a pathwise `OutputSatisfies` invariant on the first program. -/
theorem isCostBounded_bind_of_outputSatisfies {Q α β : Type} {R : Q → Type}
    {c : ℕ ⊕ Q → ℕ} {P : α → Prop} {p : ProbOracleComp R α} {f : α → ProbOracleComp R β}
    {n m : ℕ} (hp : IsCostBounded c p n) (hP : OutputSatisfies P p)
    (hf : ∀ a, P a → IsCostBounded c (f a) m) :
    IsCostBounded c (p >>= f) (n + m) := by
  induction hp with
  | pure a n => exact (hf a hP).mono (Nat.le_add_left m n)
  | liftBind q cont a _ ih =>
    have hstep := IsCostBounded.liftBind q (fun r => cont r >>= f) (a + m) fun r => ih r (hP r)
    simpa only [bind_assoc, Nat.add_assoc, Nat.add_comm m (c q)] using hstep

/-- `OutputSatisfies` under `Bind.bind` when every continuation satisfies `P`. -/
theorem outputSatisfies_bind {Q α β : Type} {R : Q → Type} {P : β → Prop}
    (m : ProbOracleComp R α) {f : α → ProbOracleComp R β}
    (hf : ∀ a, OutputSatisfies P (f a)) :
    OutputSatisfies P (m >>= f) := by
  induction m with
  | pure a => exact hf a
  | liftBind _ _ ih => exact fun r => ih r

/-- `OutputSatisfies` under `Bind.bind` using a pathwise invariant on the first computation. -/
theorem outputSatisfies_bind_of {Q α β : Type} {R : Q → Type} {P : α → Prop} {P' : β → Prop}
    {m : ProbOracleComp R α} (hm : OutputSatisfies P m) {f : α → ProbOracleComp R β}
    (hf : ∀ a, P a → OutputSatisfies P' (f a)) :
    OutputSatisfies P' (m >>= f) := by
  induction m with
  | pure a => exact hf a hm
  | liftBind _ _ ih => exact fun r => ih r (hm r)

/-- `OutputSatisfies` propagates through `ProbOracleComp.simulateState`. -/
theorem outputSatisfies_simulateState {Q₁ Q₂ S α : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
    {P : α → Prop} (step : (q : Q₁) → StateT S (ProbOracleComp R₂) (R₁ q))
    {prog : ProbOracleComp R₁ α} (hP : OutputSatisfies P prog) (s : S) :
    OutputSatisfies (fun x : α × S => P x.1) ((ProbOracleComp.simulateState step prog).run s) := by
  induction prog generalizing s with
  | pure a => exact hP
  | liftBind op cont ih =>
    rcases op with _ | q
    · exact fun x => ih x (hP x) s
    · exact outputSatisfies_bind ((step q).run s) fun rs => ih rs.1 (hP rs.1) rs.2

/-- Combine two independent cost bounds on a `ProbOracleComp` into `c₁ + k * c₂`. -/
theorem isCostBounded_add_scale {Q α : Type} {R : Q → Type}
    {c₁ c₂ : Q → ℕ} {prog : ProbOracleComp R α} {n₁ n₂ k : ℕ}
    (h₁ : IsCostBounded (Sum.elim (fun _ => 0) c₁) prog n₁)
    (h₂ : IsCostBounded (Sum.elim (fun _ => 0) c₂) prog n₂) :
    IsCostBounded (Sum.elim (fun _ => 0) (fun q => c₁ q + k * c₂ q)) prog (n₁ + k * n₂) := by
  induction h₁ generalizing n₂ with
  | pure a n₁ => exact .pure a (n₁ + k * n₂)
  | liftBind op cont a _ ih =>
    obtain ⟨h2le, h2cont⟩ := IsCostBounded.liftBind_iff.mp h₂
    rcases op with m | q
    · simp only [Sum.elim_inl, Nat.add_zero, Nat.sub_zero] at h2cont ⊢
      exact (IsCostBounded.liftBind (cost := Sum.elim (fun _ => 0) (fun q => c₁ q + k * c₂ q))
        (Sum.inl m) cont (a + k * n₂) fun x => ih x (h2cont x)).mono (by simp)
    · simp only [Sum.elim_inr] at h2le h2cont ⊢
      obtain ⟨n₂', rfl⟩ := Nat.exists_eq_add_of_le' h2le
      rw [Nat.add_sub_cancel] at h2cont
      refine (IsCostBounded.liftBind (cost := Sum.elim (fun _ => 0) (fun q => c₁ q + k * c₂ q))
        (Sum.inr q) cont (a + k * n₂') fun r => ih r (h2cont r)).mono ?_
      simp only [Sum.elim_inr, Nat.mul_add]
      omega

/-- `OutputSatisfies` under `Functor.map`. -/
theorem outputSatisfies_map {Q α β : Type} {R : Q → Type}
    {P : α → Prop} {P' : β → Prop} {f : α → β} (hPP' : ∀ a, P a → P' (f a))
    {p : ProbOracleComp R α} (hp : OutputSatisfies P p) :
    OutputSatisfies P' (f <$> p) := by
  induction p with
  | pure a => exact hPP' a hp
  | liftBind _ _ ih => exact fun r => ih r (hp r)

/-- `OutputSatisfies` propagates through `ProbOracleComp.simulate`. -/
theorem outputSatisfies_simulate {Q₁ Q₂ α : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
    (f : (q : Q₁) → ProbOracleComp R₂ (R₁ q)) {P : α → Prop}
    {p : ProbOracleComp R₁ α} (hp : OutputSatisfies P p) :
    OutputSatisfies P (ProbOracleComp.simulate f p) := by
  induction p with
  | pure a => exact hp
  | liftBind op _ ih =>
    rcases op with _ | q
    · exact fun r => ih r (hp r)
    · exact outputSatisfies_bind (f q) fun r => ih r (hp r)

/-- Cost-bound preservation through `ProbOracleComp.simulate`. -/
theorem isCostBounded_simulate {Q₁ Q₂ α : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
    {c₁ : Q₁ → ℕ} {c₂ : Q₂ → ℕ}
    {h : (q : Q₁) → ProbOracleComp R₂ (R₁ q)}
    (hh : ∀ q, IsCostBounded (Sum.elim (fun _ => 0) c₂) (h q) (c₁ q))
    {prog : ProbOracleComp R₁ α} {n : ℕ}
    (hp : IsCostBounded (Sum.elim (fun _ => 0) c₁) prog n) :
    IsCostBounded (Sum.elim (fun _ => 0) c₂) (ProbOracleComp.simulate h prog) n := by
  induction hp with
  | pure a n => exact .pure a n
  | liftBind op cont _ _ ih =>
    rcases op with k | q
    · change IsCostBounded (Sum.elim (fun _ => 0) c₂)
        (ProbOracleComp.simulate h (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)) _
      rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      exact ProbOracleComp.isCostBounded_sample_bind fun x => by simpa using ih x
    · change IsCostBounded (Sum.elim (fun _ => 0) c₂)
        (ProbOracleComp.simulate h (ProbOracleComp.query q >>= cont)) _
      rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      exact ((hh q).bind fun r => ih r).mono (by simp [Nat.add_comm])

end OutputBounds

/-! ### External Oracles, Executable Prefix Simulator, and Extractors -/

section ExtractorInterface

/-- Interactive oracle queries to `(Com, Tag, Derive)` used by ROM adversaries and straight-line
extractors. -/
inductive ExtQuery (Key ComDigest Salt Context : Type) where
  /-- Query `Com(key)`. -/
  | com (key : Key)
  /-- Query `Tag(c, salt, ctxIss)`. -/
  | tag (c : ComDigest) (salt : Salt) (ctxIss : Context)
  /-- Query `Derive(key, ctxRed, ctr)`. -/
  | derive (key : Key) (ctxRed : Context) (ctr : ℕ)

/-- Oracle response specification for `ExtQuery`. -/
abbrev extReply (Key ComDigest Salt Context Target Nullifier : Type) :
    ExtQuery Key ComDigest Salt Context → Type
  | .com _ => ComDigest
  | .tag _ _ _ => Target
  | .derive _ _ _ => Nullifier

/-- Query cost counting `Com` calls in `ExtQuery`. -/
def extComCost {Key ComDigest Salt Context : Type} :
    ExtQuery Key ComDigest Salt Context → ℕ
  | .com _ => 1
  | .tag _ _ _ => 0
  | .derive _ _ _ => 0

/-- Query cost counting `Tag` calls in `ExtQuery`. -/
def extTagCost {Key ComDigest Salt Context : Type} :
    ExtQuery Key ComDigest Salt Context → ℕ
  | .com _ => 0
  | .tag _ _ _ => 1
  | .derive _ _ _ => 0

/-- Query cost counting `Derive` calls in `ExtQuery`. -/
def extDeriveCost {Key ComDigest Salt Context : Type} :
    ExtQuery Key ComDigest Salt Context → ℕ
  | .com _ => 0
  | .tag _ _ _ => 0
  | .derive _ _ _ => 1

/-- Executable `ProbComp` zero-knowledge simulator for `VoleVitH.PrefixSim`: `simP` generates
simulated proofs without a witness and `simH` answers `H`-queries while optionally logging at most
one `(proofIdx, prefixGuess)` pair. -/
structure ProbPrefixSim (Stmt WitPre Proof HQ HOut SimState : Type) where
  /-- Initial simulator state. -/
  init : SimState
  /-- Witness-free proof simulator `Sim_P(x)`. -/
  simP : Stmt → StateT SimState ProbComp (Option Proof)
  /-- Random-oracle simulator `Sim_H(q)` emitting `(answer, optionalGuess)`. -/
  simH : HQ → StateT SimState ProbComp (HOut × Option (ℕ × WitPre))

/-- Run deterministic `vithVerify` against `Sim.simH` starting from `simSt` (discarding guesses). -/
def runVerifySimH {Stmt WitPre Proof HQ HOut SimState : Type}
    (sim : ProbPrefixSim Stmt WitPre Proof HQ HOut SimState)
    (vithVerify : Stmt → Proof → OracleComp (fun _ : HQ => HOut) Bool)
    (x : Stmt) (pf : Proof) (simSt : SimState) : ProbComp (Bool × SimState) :=
  (OracleComp.interpret (m := StateT SimState ProbComp)
    (fun hq s => do
      let ((y, _), s') ← (sim.simH hq).run s
      return (y, s'))
    (vithVerify x pf)).run simSt

/-- Oracle-aware straight-line extractor `Ext(st_Sim, x, zkp)` with explicit per-call query
budgets `(qComPerCall, qTagPerCall, qDerivePerCall)` to `(Com, Tag, Derive)`. -/
structure VitHExtractor
    (SimState Inst Wit Proof Key ComDigest Salt Context Target Nullifier : Type) where
  /-- Extraction program accessing `(Com, Tag, Derive)`. -/
  extract : SimState → Inst → Proof →
    ProbOracleComp (extReply Key ComDigest Salt Context Target Nullifier) (Option Wit)
  /-- Per-call `Com` query upper bound. -/
  qComPerCall : ℕ
  /-- Per-call `Tag` query upper bound. -/
  qTagPerCall : ℕ
  /-- Per-call `Derive` query upper bound. -/
  qDerivePerCall : ℕ
  /-- `extract` makes at most `qComPerCall` `Com` queries. -/
  comBounded : ∀ st x pf,
    IsCostBounded (Sum.elim (fun _ => 0) (extComCost (Key := Key) (ComDigest := ComDigest)
      (Salt := Salt) (Context := Context))) (extract st x pf) qComPerCall
  /-- `extract` makes at most `qTagPerCall` `Tag` queries. -/
  tagBounded : ∀ st x pf,
    IsCostBounded (Sum.elim (fun _ => 0) (extTagCost (Key := Key) (ComDigest := ComDigest)
      (Salt := Salt) (Context := Context))) (extract st x pf) qTagPerCall
  /-- `extract` makes at most `qDerivePerCall` `Derive` queries. -/
  deriveBounded : ∀ st x pf,
    IsCostBounded (Sum.elim (fun _ => 0) (extDeriveCost (Key := Key) (ComDigest := ComDigest)
      (Salt := Salt) (Context := Context))) (extract st x pf) qDerivePerCall

/-- `Tag`-free candidate extractor producing at most `qCand` candidate witnesses per proof while
making zero `Tag` queries and bounded `(Com, Derive)` queries. -/
structure VitHCandidateExtractor
    (SimState Inst Wit Proof Key ComDigest Salt Context Target Nullifier : Type) where
  /-- Candidate generation program accessing only `(Com, Derive)` (zero `Tag` queries). -/
  candidates : SimState → Inst → Proof →
    ProbOracleComp (extReply Key ComDigest Salt Context Target Nullifier) (List Wit)
  /-- Maximum number of candidates output per call. -/
  qCand : ℕ
  /-- Every execution outputs at most `qCand` candidates. -/
  candBound : ∀ st x pf, OutputSatisfies (fun ws => ws.length ≤ qCand) (candidates st x pf)
  /-- Per-call `Com` query bound. -/
  qComPerCall : ℕ
  /-- Per-call `Derive` query bound. -/
  qDerivePerCall : ℕ
  /-- `candidates` makes at most `qComPerCall` `Com` queries. -/
  comBounded : ∀ st x pf,
    IsCostBounded (Sum.elim (fun _ => 0) (extComCost (Key := Key) (ComDigest := ComDigest)
      (Salt := Salt) (Context := Context))) (candidates st x pf) qComPerCall
  /-- `candidates` makes zero `Tag` queries. -/
  tagFree : ∀ st x pf,
    IsCostBounded (Sum.elim (fun _ => 0) (extTagCost (Key := Key) (ComDigest := ComDigest)
      (Salt := Salt) (Context := Context))) (candidates st x pf) 0
  /-- `candidates` makes at most `qDerivePerCall` `Derive` queries. -/
  deriveBounded : ∀ st x pf,
    IsCostBounded (Sum.elim (fun _ => 0) (extDeriveCost (Key := Key) (ComDigest := ComDigest)
      (Salt := Salt) (Context := Context))) (candidates st x pf) qDerivePerCall

/-- Helper checking show-bound validity `1 ≤ B` and optional `maxShowsCap`. -/
def voleValidBound (maxShowsCap : Option ℕ) (B : ℕ) : Bool :=
  decide (1 ≤ B) && match maxShowsCap with | none => true | some cap => decide (B ≤ cap)

/-- Find the first candidate witness in `ws` whose `(Com, Tag, Derive)` equations satisfy
`RedeemRel` (using `ExtQuery`). -/
def pickValidCandidate {PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ HOut : Type} [DecidableEq PK] [DecidableEq ComDigest] [DecidableEq Target]
    [DecidableEq Nullifier]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut)
    (x : RedeemInstance PK Context Challenge Nullifier) :
    List (RedeemWitness Key Preimage ComDigest Salt) →
      ProbOracleComp (extReply Key ComDigest Salt Context Target Nullifier)
        (Option (RedeemWitness Key Preimage ComDigest Salt))
  | [] => pure none
  | w :: rest => do
    let c ← ProbOracleComp.query (.com w.key)
    let t ← ProbOracleComp.query (.tag w.com w.salt x.ctxIss)
    let nf ← ProbOracleComp.query (.derive w.key x.ctxRed w.ctr)
    let ok : Bool :=
      validPolicyList p.validPK p.maxAnchorsCap x.policy &&
      voleValidBound p.maxShowsCap x.bound &&
      decide (w.ctr < x.bound) &&
      decide (c = w.com) &&
      decide (nf = x.nf) &&
      match x.policy[w.anchorIdx]? with
      | some pkI => decide (t = p.sys.eval pkI w.preimage)
      | none => false
    if ok then pure (some w) else pickValidCandidate p x rest

/-- Any query-cost function charging at most `1` total across `(Com, Tag, Derive)` per candidate
bounds `pickValidCandidate p x ws` by `ws.length`. -/
theorem pickValidCandidate_isCostBounded {PK SK Target Preimage Key ComDigest Salt Context
    Challenge Nullifier Proof HQ HOut : Type} [DecidableEq PK] [DecidableEq ComDigest]
    [DecidableEq Target] [DecidableEq Nullifier]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut)
    (x : RedeemInstance PK Context Challenge Nullifier)
    (cost : ExtQuery Key ComDigest Salt Context → ℕ)
    (hstep : ∀ k c salt ctx ctxRed ctr,
      cost (.com k) + cost (.tag c salt ctx) + cost (.derive k ctxRed ctr) ≤ 1)
    (ws : List (RedeemWitness Key Preimage ComDigest Salt)) :
    IsCostBounded (Sum.elim (fun _ => 0) cost) (pickValidCandidate p x ws) ws.length := by
  let spec := extReply Key ComDigest Salt Context Target Nullifier
  induction ws with
  | nil => exact .pure none 0
  | cons w rest ih =>
    dsimp only [pickValidCandidate]
    have hq := fun q => ProbOracleComp.isCostBounded_query (spec := spec) cost q
    refine ((hq (.com w.key)).bind fun _ => (hq (.tag w.com w.salt x.ctxIss)).bind fun _ =>
      (hq (.derive w.key x.ctxRed w.ctr)).bind fun _ => by
        split_ifs
        · exact .pure (some w) rest.length
        · exact ih).mono ?_
    have hle := hstep w.key w.com w.salt x.ctxIss x.ctxRed w.ctr
    simp only [List.length_cons]
    omega

/-- Convert a `Tag`-free `VitHCandidateExtractor` into a `VitHExtractor` via `pickValidCandidate`.
-/
def VitHCandidateExtractor.toExtractor {PK SK Target Preimage Key ComDigest Salt Context Challenge
    Nullifier Proof HQ HOut SimState : Type} [DecidableEq PK] [DecidableEq ComDigest]
    [DecidableEq Target] [DecidableEq Nullifier]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut)
    (CExt : VitHCandidateExtractor SimState (RedeemInstance PK Context Challenge Nullifier)
      (RedeemWitness Key Preimage ComDigest Salt) Proof Key ComDigest Salt Context Target
      Nullifier) :
    VitHExtractor SimState (RedeemInstance PK Context Challenge Nullifier)
      (RedeemWitness Key Preimage ComDigest Salt) Proof Key ComDigest Salt Context Target
      Nullifier where
  extract st x pf := do
    let ws ← CExt.candidates st x pf
    pickValidCandidate p x ws
  qComPerCall := CExt.qComPerCall + CExt.qCand
  qTagPerCall := CExt.qCand
  qDerivePerCall := CExt.qDerivePerCall + CExt.qCand
  comBounded st x pf :=
    isCostBounded_bind_of_outputSatisfies (CExt.comBounded st x pf) (CExt.candBound st x pf)
      fun ws hws => (pickValidCandidate_isCostBounded p x extComCost
        (fun _ _ _ _ _ _ => by simp [extComCost]) ws).mono hws
  tagBounded st x pf := by
    simpa only [Nat.zero_add] using
      isCostBounded_bind_of_outputSatisfies (CExt.tagFree st x pf) (CExt.candBound st x pf)
        fun ws hws => (pickValidCandidate_isCostBounded p x extTagCost
          (fun _ _ _ _ _ _ => by simp [extTagCost]) ws).mono hws
  deriveBounded st x pf :=
    isCostBounded_bind_of_outputSatisfies (CExt.deriveBounded st x pf) (CExt.candBound st x pf)
      fun ws hws => (pickValidCandidate_isCostBounded p x extDeriveCost
        (fun _ _ _ _ _ _ => by simp [extDeriveCost]) ws).mono hws

end ExtractorInterface

/-! ### Definition 7: Oracle-Aware Simulation Extractability -/

section SimExt

/-- Queries available to a Definition 7 simulation-extractability adversary: `Sim_H`, `Sim_P`,
and external relation oracles `(Com, Tag, Derive)`. -/
inductive SimExtQuery (Inst HQ Key ComDigest Salt Context : Type) where
  /-- Query `Sim_H`. -/
  | simH (q : HQ)
  /-- Query `Sim_P(x)` (recording `x` in `Q_Sim` whenever the returned proof verifies). -/
  | simP (x : Inst)
  /-- Query external relation oracle `(Com, Tag, Derive)`. -/
  | ext (q : ExtQuery Key ComDigest Salt Context)

/-- Oracle response specification for `SimExtQuery`. -/
abbrev simExtReply (Inst Proof HQ HOut Key ComDigest Salt Context Target Nullifier : Type) :
    SimExtQuery Inst HQ Key ComDigest Salt Context → Type
  | .simH _ => HOut
  | .simP _ => Option Proof
  | .ext q => extReply Key ComDigest Salt Context Target Nullifier q

/-- Query cost counting `Sim_H` calls. -/
def simExtHCost {Inst HQ Key ComDigest Salt Context : Type} :
    SimExtQuery Inst HQ Key ComDigest Salt Context → ℕ
  | .simH _ => 1
  | _ => 0

/-- Query cost counting `Sim_P` calls. -/
def simExtPCost {Inst HQ Key ComDigest Salt Context : Type} :
    SimExtQuery Inst HQ Key ComDigest Salt Context → ℕ
  | .simP _ => 1
  | _ => 0

/-- Query cost counting external `Com` calls. -/
def simExtComCost {Inst HQ Key ComDigest Salt Context : Type} :
    SimExtQuery Inst HQ Key ComDigest Salt Context → ℕ
  | .ext (.com _) => 1
  | _ => 0

/-- Query cost counting external `Tag` calls. -/
def simExtTagCost {Inst HQ Key ComDigest Salt Context : Type} :
    SimExtQuery Inst HQ Key ComDigest Salt Context → ℕ
  | .ext (.tag _ _ _) => 1
  | _ => 0

/-- Query cost counting external `Derive` calls. -/
def simExtDeriveCost {Inst HQ Key ComDigest Salt Context : Type} :
    SimExtQuery Inst HQ Key ComDigest Salt Context → ℕ
  | .ext (.derive _ _ _) => 1
  | _ => 0

/-- Definition 7 adversary outputting a list of instance-proof pairs `{(x_i, zkp_i)}`. -/
abbrev SimExtAdversary (Inst Proof HQ HOut Key ComDigest Salt Context Target Nullifier : Type) :=
  ProbOracleComp (simExtReply Inst Proof HQ HOut Key ComDigest Salt Context Target Nullifier)
    (List (Inst × Proof))

/-- Query and output-length budget predicate for a `SimExtAdversary`. -/
structure SimExtAdversaryBounded
    {Inst Proof HQ HOut Key ComDigest Salt Context Target Nullifier : Type}
    (B : SimExtAdversary Inst Proof HQ HOut Key ComDigest Salt Context Target Nullifier)
    (qSimH qSimP qCom qTag qDerive kMax : ℕ) : Prop where
  /-- `Sim_H` query budget. -/
  simHBound : IsCostBounded (Sum.elim (fun _ => 0) simExtHCost) B qSimH
  /-- `Sim_P` query budget. -/
  simPBound : IsCostBounded (Sum.elim (fun _ => 0) simExtPCost) B qSimP
  /-- `Com` query budget. -/
  comBound : IsCostBounded (Sum.elim (fun _ => 0) simExtComCost) B qCom
  /-- `Tag` query budget. -/
  tagBound : IsCostBounded (Sum.elim (fun _ => 0) simExtTagCost) B qTag
  /-- `Derive` query budget. -/
  deriveBound : IsCostBounded (Sum.elim (fun _ => 0) simExtDeriveCost) B qDerive
  /-- Output list length bound. -/
  outBound : OutputSatisfies (fun pairs => pairs.length ≤ kMax) B

/-- State of the Definition 7 simulation-extractability game. -/
structure SimExtState (SimState Inst : Type) where
  /-- Current simulator state `st_Sim`. -/
  simState : SimState
  /-- Simulated accepting instances `Q_Sim`. -/
  qSim : List Inst

/-- Definition 7 simulation-extractability game relative to fixed external oracles `O` and a
list-valued candidate extractor `extract` (covering both single-witness `Option.toList <$> Ext`
and candidate-list `CExt.candidates`). -/
noncomputable def simExtGame {Inst Wit Proof HQ HOut WitPre Key ComDigest Salt Context Target
    Nullifier SimState : Type} [DecidableEq Inst]
    (vith : VoleOracles Key ComDigest Salt Context Target Nullifier →
      VitHSystem Inst Wit Proof HQ HOut)
    (sim : ProbPrefixSim Inst WitPre Proof HQ HOut SimState)
    (extract : SimState → Inst → Proof →
      ProbOracleComp (extReply Key ComDigest Salt Context Target Nullifier) (List Wit))
    (O : VoleOracles Key ComDigest Salt Context Target Nullifier)
    (B : SimExtAdversary Inst Proof HQ HOut Key ComDigest Salt Context Target Nullifier) :
    Experiment :=
  open Classical in
  let evalExt : (q : ExtQuery Key ComDigest Salt Context) →
      ProbComp (extReply Key ComDigest Salt Context Target Nullifier q) := fun q =>
    match q with
    | .com k => pure (O.com k)
    | .tag c salt ctx => pure (O.tag (c, salt, ctx))
    | .derive k ctx ctr => pure (O.derive (k, ctx, ctr))
  let handler : (q : SimExtQuery Inst HQ Key ComDigest Salt Context) →
      StateT (SimExtState SimState Inst) ProbComp
        (simExtReply Inst Proof HQ HOut Key ComDigest Salt Context Target Nullifier q) :=
    fun q st =>
      match q with
      | .simH hq => do
        let ((y, _), s') ← (sim.simH hq).run st.simState
        return (y, { st with simState := s' })
      | .simP x => do
        let (pf?, s₁) ← (sim.simP x).run st.simState
        match pf? with
        | none => return (none, { st with simState := s₁ })
        | some pf => do
          let (ok, s₂) ← runVerifySimH sim (vith O).verify x pf s₁
          let qSim' := if ok then x :: st.qSim else st.qSim
          return (some pf, ⟨s₂, qSim'⟩)
      | .ext eq => do
        let r ← evalExt eq
        return (r, st)
  do
    let (pairs, stEnd) ← (B.runState handler).run ⟨sim.init, []⟩
    let rec /-- Sequentially extract and verify each output pair `(x, pf)`, returning `true` on the
      first valid non-simulated pair with no valid extracted witness. -/
      checkAll : List (Inst × Proof) → SimState → ProbComp Bool
      | [], _ => pure false
      | (x, pf) :: rest, s => do
        let ws ← (extract stEnd.simState x pf).run evalExt
        let (ok, s') ← runVerifySimH sim (vith O).verify x pf s
        let badHere : Bool :=
          ok && decide (x ∉ stEnd.qSim) && decide (∀ w ∈ ws, ¬ (vith O).rel x w)
        if badHere then pure true else checkAll rest s'
    checkAll pairs stEnd.simState

/-- **Definition 7 (Oracle-Aware Simulation Extractability)** for concrete query and output budgets
`(qSimH, qSimP, qCom, qTag, qDerive, kMax)` and error `ε_ext : ℝ≥0`: for every oracle realization
`O` and every bounded `SimExtAdversary` `B`, `simExtGame` triggers with probability at most
`ε_ext`. -/
def SatisfiesSimExt {Inst Wit Proof HQ HOut WitPre Key ComDigest Salt Context Target Nullifier
    SimState : Type} [DecidableEq Inst]
    (vith : VoleOracles Key ComDigest Salt Context Target Nullifier →
      VitHSystem Inst Wit Proof HQ HOut)
    (sim : ProbPrefixSim Inst WitPre Proof HQ HOut SimState)
    (extract : SimState → Inst → Proof →
      ProbOracleComp (extReply Key ComDigest Salt Context Target Nullifier) (List Wit))
    (qSimH qSimP qCom qTag qDerive kMax : ℕ) (ε_ext : ℝ≥0) : Prop :=
  ∀ (O : VoleOracles Key ComDigest Salt Context Target Nullifier)
    (B : SimExtAdversary Inst Proof HQ HOut Key ComDigest Salt Context Target Nullifier),
    SimExtAdversaryBounded B qSimH qSimP qCom qTag qDerive kMax →
    Experiment.succProbability (simExtGame vith sim extract O B) ≤ ε_ext

/-- Valid concrete witness for `SatisfiesSimExt` at `ε_ext = 0`. -/
private example (qSimH qSimP qCom qTag qDerive kMax : ℕ) :
    let vith : VoleOracles Unit Unit Unit Unit Unit Unit →
        VitHSystem Unit Unit Unit Unit Unit := fun _ =>
      ⟨fun _ _ => True, fun _ _ => pure (some ()), fun _ _ => pure true⟩
    let sim : ProbPrefixSim Unit Unit Unit Unit Unit Unit :=
      ⟨(), fun _ s => pure (some (), s), fun _ s => pure (((), none), s)⟩
    let extract : Unit → Unit → Unit → ProbOracleComp (extReply Unit Unit Unit Unit Unit Unit)
        (List Unit) := fun _ _ _ => pure [()]
    SatisfiesSimExt vith sim extract qSimH qSimP qCom qTag qDerive kMax 0 := by
  intro vith sim extract O B _
  suffices ProbComp.eval (simExtGame vith sim extract O B) true = 0 by
    simp [Experiment.succProbability, Game.succProbability, this]
  unfold simExtGame
  simp only [ProbComp.eval_bind, PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun ⟨pairs, stEnd⟩ => ?_
  have hzero : ∀ (ev : (q : ExtQuery Unit Unit Unit Unit) →
      ProbComp (extReply Unit Unit Unit Unit Unit Unit q)) (ps : List (Unit × Unit)) (u : Unit),
      ProbComp.eval (simExtGame.checkAll vith sim extract O ev stEnd ps u) true = 0 := by
    intro ev ps u
    induction ps with
    | nil => simp [simExtGame.checkAll]
    | cons _ _ ih =>
      simpa [simExtGame.checkAll, extract, runVerifySimH, vith, ProbOracleComp.run,
        OracleComp.interpret_pure, ProbComp.eval_bind, ProbComp.eval_pure] using ih
  simp only [hzero _ pairs stEnd.simState, mul_zero]

/-- Invalid concrete witness for `SatisfiesSimExt` for every `ε_ext < 1`. -/
private example (qSimH qSimP qCom qTag qDerive kMax : ℕ) (hk : 1 ≤ kMax) {ε_ext : ℝ≥0}
    (hε : ε_ext < 1) :
    let vith : VoleOracles Unit Unit Unit Unit Unit Unit →
        VitHSystem Unit Unit Unit Unit Unit := fun _ =>
      ⟨fun _ _ => False, fun _ _ => pure none, fun _ _ => pure true⟩
    let sim : ProbPrefixSim Unit Unit Unit Unit Unit Unit :=
      ⟨(), fun _ s => pure (none, s), fun _ s => pure (((), none), s)⟩
    let extract : Unit → Unit → Unit → ProbOracleComp (extReply Unit Unit Unit Unit Unit Unit)
        (List Unit) := fun _ _ _ => pure []
    ¬ SatisfiesSimExt vith sim extract qSimH qSimP qCom qTag qDerive kMax ε_ext := by
  intro vith sim extract hSat
  let O : VoleOracles Unit Unit Unit Unit Unit Unit := ⟨fun _ => (), fun _ => (), fun _ => ()⟩
  let B : SimExtAdversary Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
    PFunctor.FreeM.pure [((), ())]
  have hle := hSat O B ⟨.pure _ _, .pure _ _, .pure _ _, .pure _ _, .pure _ _, hk⟩
  have h1 : Experiment.succProbability (simExtGame vith sim extract O B) = 1 := by
    simp [Experiment.succProbability, Game.succProbability, simExtGame, simExtGame.checkAll,
      B, extract, runVerifySimH, vith, ProbOracleComp.run, ProbOracleComp.runState,
      OracleComp.interpret_pure]
  rw [h1] at hle
  exact not_lt_of_ge hle hε

end SimExt

/-! ### Classical-ROM Strengthened Definition 2 Model -/

section RomDef2Model

variable {PK SK Target Preimage Key Prefix ComDigest Salt Context Challenge Nullifier Proof
  HQ HOut : Type}

/-- Combined external-and-game oracle queries of a ROM Definition 2 unforgeability adversary. -/
abbrev RomDef2Query (PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof : Type) :=
  ExtQuery Key ComDigest Salt Context ⊕
    Def2Query (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof)

/-- Response specification for `RomDef2Query`. -/
abbrev romDef2Reply (PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
    Proof : Type) :
    RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof → Type :=
  extReply Key ComDigest Salt Context Target Nullifier ⊕ₒ
    def2Reply (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof)

/-- Adaptive ROM Definition 2 adversary against VOLE-IHAT: queries internal `Π_VitH` oracle `H`
(left) and `(Com, Tag, Derive, Def2Query)` (right), outputting candidate redemption tuples. -/
abbrev RomDef2Adversary (PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
    Proof HQ HOut : Type) :=
  ProbOracleComp
    ((fun _ : HQ => HOut) ⊕ₒ
      romDef2Reply PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof)
    (List (Def2Tuple (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof)))

/-- Query cost counting direct `H` queries. -/
def romDef2HCost {PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ : Type} :
    HQ ⊕ RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Query cost counting direct `Com` queries. -/
def romDef2ComCost {PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ : Type} :
    HQ ⊕ RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof → ℕ
  | .inr (.inl (.com _)) => 1
  | _ => 0

/-- Query cost counting direct `Tag` queries. -/
def romDef2TagCost {PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ : Type} :
    HQ ⊕ RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof → ℕ
  | .inr (.inl (.tag _ _ _)) => 1
  | _ => 0

/-- Query cost counting direct `Derive` queries. -/
def romDef2DeriveCost {PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ : Type} :
    HQ ⊕ RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof → ℕ
  | .inr (.inl (.derive _ _ _)) => 1
  | _ => 0

/-- Query cost counting `OKeyGen` calls. -/
def romDef2KeyGenCost {PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ : Type} :
    HQ ⊕ RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof → ℕ
  | .inr (.inr .keyGen) => 1
  | _ => 0

/-- Query cost counting `OIssue` calls. -/
def romDef2IssueCost {PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ : Type} :
    HQ ⊕ RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof → ℕ
  | .inr (.inr (.issue _ _ _)) => 1
  | _ => 0

/-- Query cost counting `OHonestIssue` calls. -/
def romDef2HonCost {PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ : Type} :
    HQ ⊕ RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof → ℕ
  | .inr (.inr (.honestIssue _ _)) => 1
  | _ => 0

/-- Query cost counting `OHonestRedeem` calls. -/
def romDef2RedeemCost {PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ : Type} :
    HQ ⊕ RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof → ℕ
  | .inr (.inr (.honestRedeem _ _ _ _ _ _)) => 1
  | _ => 0

/-- Explicit query and output-length budgets for a ROM Definition 2 adversary. -/
structure RomDef2Budgets where
  /-- Direct `H` queries `q_H`. -/
  qH : ℕ
  /-- Direct `Com` queries `q_Com`. -/
  qCom : ℕ
  /-- Direct `Tag` queries `q_Tag`. -/
  qTag : ℕ
  /-- Direct `Derive` queries `q_Derive`. -/
  qDerive : ℕ
  /-- Anchor key generations `q_KeyGen` (`η`). -/
  qKeyGen : ℕ
  /-- Adversarial issuances `q_Issue` (`ℓ`). -/
  qIssue : ℕ
  /-- Honest client issuances `q_Hon` (`ζ`). -/
  qHon : ℕ
  /-- Honest client redemptions `q_Redeem`. -/
  qRedeem : ℕ
  /-- Maximum number of output tuples `k_max`. -/
  kMax : ℕ

/-- Budget predicate asserting that `A` respects every query and output bound in `B`. -/
structure RomDef2AdversaryBounded
    (A : RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) (B : RomDef2Budgets) : Prop where
  /-- Direct `H` query bound. -/
  hBound : IsCostBounded (Sum.elim (fun _ => 0) romDef2HCost) A B.qH
  /-- Direct `Com` query bound. -/
  comBound : IsCostBounded (Sum.elim (fun _ => 0) romDef2ComCost) A B.qCom
  /-- Direct `Tag` query bound. -/
  tagBound : IsCostBounded (Sum.elim (fun _ => 0) romDef2TagCost) A B.qTag
  /-- Direct `Derive` query bound. -/
  deriveBound : IsCostBounded (Sum.elim (fun _ => 0) romDef2DeriveCost) A B.qDerive
  /-- `OKeyGen` query bound. -/
  keyGenBound : IsCostBounded (Sum.elim (fun _ => 0) romDef2KeyGenCost) A B.qKeyGen
  /-- `OIssue` query bound. -/
  issueBound : IsCostBounded (Sum.elim (fun _ => 0) romDef2IssueCost) A B.qIssue
  /-- `OHonestIssue` query bound. -/
  honBound : IsCostBounded (Sum.elim (fun _ => 0) romDef2HonCost) A B.qHon
  /-- `OHonestRedeem` query bound. -/
  redeemBound : IsCostBounded (Sum.elim (fun _ => 0) romDef2RedeemCost) A B.qRedeem
  /-- Every execution outputs at most `B.kMax` tuples. -/
  outBound : OutputSatisfies (fun outs => outs.length ≤ B.kMax) A

/-- Finite-domain table bundle representing the three independent random oracles `(Com, Tag,
Derive)` truncated to show counters `ctr < maxCtr`. -/
structure VoleOracleTables (Key ComDigest Salt Context Target Nullifier : Type) (maxCtr : ℕ) where
  /-- Commitment oracle `Com : Key → ComDigest`. -/
  com : Key → ComDigest
  /-- Issuance tag oracle `Tag : ComDigest × Salt × Context → Target`. -/
  tag : ComDigest × Salt × Context → Target
  /-- Nullifier derivation oracle `Derive : Key × Context × Fin maxCtr → Nullifier`. -/
  deriveFin : Key × Context × Fin maxCtr → Nullifier

/-- Extend `VoleOracleTables` to `VoleOracles` using `default` for counters `≥ maxCtr`. -/
def VoleOracleTables.toVoleOracles {Key ComDigest Salt Context Target Nullifier : Type}
    [Inhabited Nullifier] {maxCtr : ℕ}
    (tbl : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr) :
    VoleOracles Key ComDigest Salt Context Target Nullifier where
  com := tbl.com
  tag := tbl.tag
  derive kcc :=
    let (k, ctx, ctr) := kcc
    if hlt : ctr < maxCtr then tbl.deriveFin (k, ctx, ⟨ctr, hlt⟩) else default

/-- Uniform sampler over `VoleOracleTables`. -/
noncomputable def sampleVoleOracles (Key ComDigest Salt Context Target Nullifier : Type)
    (maxCtr : ℕ) [Fintype Key] [DecidableEq Key] [Fintype ComDigest] [DecidableEq ComDigest]
    [Nonempty ComDigest] [Fintype Salt] [DecidableEq Salt] [Fintype Context] [DecidableEq Context]
    [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier] :
    ProbComp (VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr) := do
  let com ← ProbComp.uniform (Key → ComDigest)
  let tag ← ProbComp.uniform (ComDigest × Salt × Context → Target)
  let deriveFin ← ProbComp.uniform (Key × Context × Fin maxCtr → Nullifier)
  return ⟨com, tag, deriveFin⟩

/-- Expand `ProbComp.eval (sampleVoleOracles ...)` into nested uniform `PMF` draws over
`com`, `tag`, and `deriveFin`. -/
theorem eval_sampleVoleOracles_eq (Key ComDigest Salt Context Target Nullifier : Type) (maxCtr : ℕ)
    [Fintype Key] [DecidableEq Key] [Fintype ComDigest] [DecidableEq ComDigest]
    [Nonempty ComDigest] [Fintype Salt] [DecidableEq Salt] [Fintype Context] [DecidableEq Context]
    [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier] :
    ProbComp.eval (sampleVoleOracles Key ComDigest Salt Context Target Nullifier maxCtr) =
      (PMF.uniformOfFintype (Key → ComDigest)).bind fun com =>
        (PMF.uniformOfFintype (ComDigest × Salt × Context → Target)).bind fun tag =>
          (PMF.uniformOfFintype (Key × Context × Fin maxCtr → Nullifier)).map fun deriveFin =>
            ⟨com, tag, deriveFin⟩ := by
  simp only [sampleVoleOracles, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rfl

/-- Decidable Boolean check of the `Prefix × RedeemWitness` redemption relation for
`VoleVitH.SatisfiesPrefixUnpredictableZK`: checks `pre = prefixOfKey w.key` and all seven clauses
of `RedeemRel`. -/
def redeemRelBool [DecidableEq PK] [DecidableEq Prefix] [DecidableEq ComDigest]
    [DecidableEq Target] [DecidableEq Nullifier]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut)
    (prefixOfKey : Key → Prefix)
    (O : VoleOracles Key ComDigest Salt Context Target Nullifier)
    (x : RedeemInstance PK Context Challenge Nullifier)
    (pw : Prefix × RedeemWitness Key Preimage ComDigest Salt) : Bool :=
  let (pre, w) := pw
  decide (pre = prefixOfKey w.key) &&
  validPolicyList p.validPK p.maxAnchorsCap x.policy &&
  voleValidBound p.maxShowsCap x.bound &&
  decide (w.ctr < x.bound) &&
  decide (O.com w.key = w.com) &&
  decide (O.derive (w.key, x.ctxRed, w.ctr) = x.nf) &&
  match x.policy[w.anchorIdx]? with
  | some pkI => decide (O.tag (w.com, w.salt, x.ctxIss) = p.sys.eval pkI w.preimage)
  | none => false

/-- `redeemRelBool` holds iff the prefix matches `prefixOfKey w.key` and `RedeemRel` holds. -/
theorem redeemRelBool_eq_true_iff [DecidableEq PK] [DecidableEq Prefix] [DecidableEq ComDigest]
    [DecidableEq Target] [DecidableEq Nullifier]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut)
    (prefixOfKey : Key → Prefix)
    (O : VoleOracles Key ComDigest Salt Context Target Nullifier)
    (x : RedeemInstance PK Context Challenge Nullifier)
    (pw : Prefix × RedeemWitness Key Preimage ComDigest Salt) :
    redeemRelBool p prefixOfKey O x pw = true ↔
      pw.1 = prefixOfKey pw.2.key ∧
        RedeemRel p.validPK p.maxShowsCap p.maxAnchorsCap p.sys.eval O x pw.2 := by
  rcases pw with ⟨pre, w⟩
  unfold redeemRelBool voleValidBound
  dsimp only
  by_cases hlt : w.anchorIdx < x.policy.length
  · rw [List.getElem?_eq_getElem hlt]
    constructor
    · intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨hpre, hpol⟩, h1, hcap⟩, hctr⟩, hcom⟩, hder⟩, htag⟩
      exact ⟨hpre, ⟨hpol, ⟨h1, fun cap hc => by simpa [hc] using hcap⟩, hlt, hctr, hcom, htag,
        hder⟩⟩
    · rintro ⟨hpre, ⟨hpol, ⟨h1, hcap⟩, _, hctr, hcom, htag, hder⟩⟩
      have hcapB : (match p.maxShowsCap with | none => true | some cap => decide (x.bound ≤ cap)) =
          true := by
        cases hc : p.maxShowsCap with
        | none => rfl
        | some cap => exact decide_eq_true (hcap cap hc)
      simp [hpre, hpol, h1, hcapB, hctr, hcom, htag, hder]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
    exact ⟨by simp, fun ⟨_, hrel⟩ => (hlt hrel.anchorIdx_lt).elim⟩

open Classical in
/-- Strengthened Definition 2 acceptance predicate evaluated from public transcript data and
`allVerified` (matching `Syntax.def2AcceptStrong` verbatim). -/
noncomputable def def2AcceptStrongList [DecidableEq Context] [DecidableEq Nullifier]
    (pks : List PK)
    (issued : List (Def2IssueRecord (voleIhatTypes PK SK Preimage Key ComDigest Salt Context
      Challenge Nullifier Proof)))
    (honestLog : List (Def2HonestRedeemEntry (voleIhatTypes PK SK Preimage Key ComDigest Salt
      Context Challenge Nullifier Proof)))
    (outs : List (Def2Tuple (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge
      Nullifier Proof)))
    (allVerified : Bool) : Bool :=
  allVerified &&
    decide (∀ i : Fin outs.length, ∀ pk ∈ outs[i].policy, pk ∈ pks) &&
    decide (∀ i j : Fin outs.length, i ≠ j →
      outs[i].ctxIss = outs[j].ctxIss → outs[i].ctxRed = outs[j].ctxRed →
      outs[i].proof.1 ≠ outs[j].proof.1) &&
    decide (∀ i : Fin outs.length,
      ⟨outs[i].policy, outs[i].ctxIss, outs[i].ctxRed, outs[i].chal, outs[i].bound,
        outs[i].proof.1⟩ ∉ honestLog) &&
    decide (HasHonestNullifierReuse honestLog (outs.map fun t => t.proof.1) ∨
      ¬ HasInjectiveMatch issued outs)

/-- Challenger state threaded through `def2PVProg` inside `VoleVitH.PVSpec`. -/
structure Def2PVState (PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof : Type)
    where
  /-- Generated honest anchor key pairs. -/
  keys : List (IHAT.KeyPair PK SK)
  /-- Adversarial issuance records from `OIssue`. -/
  issued : List (Def2IssueRecord (voleIhatTypes PK SK Preimage Key ComDigest Salt Context
    Challenge Nullifier Proof))
  /-- Honest client records `(pk, ctxIss, endorsement?)`. -/
  honest : List (PK × Context × Option (VoleMoleEndorsement Key Salt Preimage))
  /-- Verified honest redemption log `Q`. -/
  honestLog : List (Def2HonestRedeemEntry (voleIhatTypes PK SK Preimage Key ComDigest Salt Context
    Challenge Nullifier Proof))

/-- Lift a deterministic `Π_VitH` verifier computation into the right `H` channel of `PVSpec`. -/
def liftVerifyToPV {Stmt WitPre WitSuf Proof HQ HOut : Type}
    (prog : OracleComp (fun _ : HQ => HOut) Bool) :
    ProbOracleComp (PVSpec Stmt WitPre WitSuf Proof HQ (fun _ => HOut)) Bool :=
  OracleComp.interpret
    (fun hq => ProbOracleComp.query
      (spec := PVSpec Stmt WitPre WitSuf Proof HQ (fun _ => HOut)) (Sum.inr hq))
    prog

/-- Sequentially verify output tuples on the right `H` channel of `PVSpec`, short-circuiting to
`false` without querying `H` when any tuple fails policy/bound validation. -/
def verifyOutputsPV [DecidableEq PK]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut)
    (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
      OracleComp (fun _ : HQ => HOut) Bool)
    (outs : List (Def2Tuple (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge
      Nullifier Proof))) :
    ProbOracleComp (PVSpec (RedeemInstance PK Context Challenge Nullifier) Prefix
      (RedeemWitness Key Preimage ComDigest Salt) Proof HQ (fun _ => HOut)) Bool :=
  if outs.all fun t =>
      validPolicyList p.validPK p.maxAnchorsCap t.policy &&
        voleValidBound p.maxShowsCap t.bound then
    let rec /-- Sequentially run `vithVerify` over `outs`. -/
      go : List (Def2Tuple (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge
        Nullifier Proof)) →
        ProbOracleComp (PVSpec (RedeemInstance PK Context Challenge Nullifier) Prefix
          (RedeemWitness Key Preimage ComDigest Salt) Proof HQ (fun _ => HOut)) Bool
      | [] => pure true
      | t :: rest => do
        let ok ← liftVerifyToPV (vithVerify
          ⟨t.policy, t.proof.1, t.ctxIss, t.ctxRed, t.chal, t.bound⟩ t.proof.2)
        let okRest ← go rest
        return ok && okRest
    go outs
  else pure false

/-- Single query step translating a `RomDef2Adversary` call into `VoleVitH.PVSpec` (using `OProve`
for `OHonestRedeem` and `H` for direct `H` queries and proof verification). -/
noncomputable def def2PVStep [DecidableEq PK] [DecidableEq Target]
    [Fintype Key] [Nonempty Key] [Fintype Salt] [Nonempty Salt]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut)
    (prefixOfKey : Key → Prefix)
    (O : VoleOracles Key ComDigest Salt Context Target Nullifier)
    {qHon : ℕ} (keys : Fin qHon → Key)
    (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
      OracleComp (fun _ : HQ => HOut) Bool)
    (q : HQ ⊕ RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof) :
    StateT (Def2PVState PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof)
      (ProbOracleComp (PVSpec (RedeemInstance PK Context Challenge Nullifier) Prefix
        (RedeemWitness Key Preimage ComDigest Salt) Proof HQ (fun _ => HOut)))
      (((fun _ : HQ => HOut) ⊕ₒ
        romDef2Reply PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
          Proof) q) := fun st =>
  let pvSpec := PVSpec (RedeemInstance PK Context Challenge Nullifier) Prefix
    (RedeemWitness Key Preimage ComDigest Salt) Proof HQ (fun _ => HOut)
  match q with
  | .inl hq => do
    let y : HOut ← ProbOracleComp.query (spec := pvSpec) (Sum.inr hq)
    return (y, st)
  | .inr (.inl (.com k)) => pure (O.com k, st)
  | .inr (.inl (.tag c salt ctx)) => pure (O.tag (c, salt, ctx), st)
  | .inr (.inl (.derive k ctx ctr)) => pure (O.derive (k, ctx, ctr), st)
  | .inr (.inr .keyGen) => do
    let kp ← ProbOracleComp.sample p.sys.keyGen
    return (kp.1, { st with keys := st.keys ++ [⟨kp.1, kp.2⟩] })
  | .inr (.inr (.issue i ctxIss c)) =>
    match st.keys[i]? with
    | none => pure (none, st)
    | some kp => do
      let salt ← ProbOracleComp.sample (ProbComp.uniform Salt)
      let s? ← ProbOracleComp.sample (p.sys.invert kp.sk (O.tag (c, salt, ctxIss)))
      return (s?.map (salt, ·), { st with issued := st.issued ++ [⟨kp.pk, ctxIss⟩] })
  | .inr (.inr (.honestIssue i ctxIss)) =>
    match st.keys[i]? with
    | none => pure ((), st)
    | some kp => do
      let key ←
        if hlt : st.honest.length < qHon then pure (keys ⟨st.honest.length, hlt⟩)
        else ProbOracleComp.sample (ProbComp.uniform Key)
      let c := O.com key
      let salt ← ProbOracleComp.sample (ProbComp.uniform Salt)
      let t := O.tag (c, salt, ctxIss)
      let s? ← ProbOracleComp.sample (p.sys.invert kp.sk t)
      let end? :=
        match s? with
        | some s => if decide (p.sys.eval kp.pk s = t) then some ⟨key, salt, s⟩ else none
        | none => none
      return ((), { st with honest := st.honest ++ [(kp.pk, ctxIss, end?)] })
  | .inr (.inr (.honestRedeem h P ctxRed chal B ctr)) =>
    match st.honest[h]? with
    | some (pk, ctxIss, some e) =>
      if validPolicyList p.validPK p.maxAnchorsCap P && decide (pk ∈ P) &&
          voleValidBound p.maxShowsCap B && decide (ctr < B) then
        let c := O.com e.key
        let t := O.tag (c, e.salt, ctxIss)
        match Cslib.ForMathlib.List.findLastMatchIdx?
            (fun pk' => decide (p.sys.eval pk' e.preimage = t)) P with
        | none => pure (none, st)
        | some idx => do
          let nf := O.derive (e.key, ctxRed, ctr)
          let x : RedeemInstance PK Context Challenge Nullifier :=
            ⟨P, nf, ctxIss, ctxRed, chal, B⟩
          let w : RedeemWitness Key Preimage ComDigest Salt :=
            ⟨e.key, ctr, e.preimage, c, e.salt, idx⟩
          let pf? : Option Proof ←
            ProbOracleComp.query (spec := pvSpec) (Sum.inl (x, (prefixOfKey e.key, w)))
          match pf? with
          | none => return (none, st)
          | some zkp => do
            let ok ← liftVerifyToPV (vithVerify x zkp)
            let log' :=
              if ok then ⟨P, ctxIss, ctxRed, chal, B, nf⟩ :: st.honestLog else st.honestLog
            return (some (nf, zkp), { st with honestLog := log' })
      else pure (none, st)
    | _ => pure (none, st)

/-- Compiled `VoleVitH.PVSpec` program for the strengthened ROM Definition 2 game: runs `A`
through `def2PVStep`, verifies all output tuples via `verifyOutputsPV`, and evaluates
`def2AcceptStrongList`. -/
noncomputable def def2PVProg [DecidableEq PK] [DecidableEq Context] [DecidableEq Target]
    [DecidableEq Nullifier] [Fintype Key] [Nonempty Key] [Fintype Salt] [Nonempty Salt]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut)
    (prefixOfKey : Key → Prefix)
    (O : VoleOracles Key ComDigest Salt Context Target Nullifier)
    {qHon : ℕ} (keys : Fin qHon → Key)
    (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
      OracleComp (fun _ : HQ => HOut) Bool)
    (A : RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) :
    ProbOracleComp (PVSpec (RedeemInstance PK Context Challenge Nullifier) Prefix
      (RedeemWitness Key Preimage ComDigest Salt) Proof HQ (fun _ => HOut)) Bool := do
  let (outs, st) ← (ProbOracleComp.simulateState
    (def2PVStep p prefixOfKey O keys vithVerify) A).run ⟨[], [], [], []⟩
  let allOk ← verifyOutputsPV p vithVerify outs
  return def2AcceptStrongList (st.keys.map IHAT.KeyPair.pk) st.issued st.honestLog outs allOk

/-- **Classical-ROM Strengthened Definition 2 Unforgeability Game (`G_0`)**: samples uniform
external oracles `(Com, Tag, Derive)` and honest client keys `keys : Fin qHon → Key`, then runs
`VoleVitH.realPVGame` on `def2PVProg` with lazy internal random oracle `H : HQ → HOut`. -/
noncomputable def romDef2StrongGame [DecidableEq PK] [DecidableEq Context] [DecidableEq Target]
    [DecidableEq Nullifier] [DecidableEq Prefix] [DecidableEq HQ]
    [Fintype HOut] [Nonempty HOut] [Fintype Key] [DecidableEq Key] [Nonempty Key]
    [Fintype ComDigest] [DecidableEq ComDigest] [Nonempty ComDigest]
    [Fintype Salt] [DecidableEq Salt] [Nonempty Salt] [Fintype Context]
    [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier]
    [Inhabited Nullifier]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut)
    (prefixOfKey : Key → Prefix) (maxCtr qHon : ℕ)
    (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
      OracleComp (fun _ : HQ => HOut) Bool)
    (A : RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) : Game :=
  (ProbComp.eval (sampleVoleOracles Key ComDigest Salt Context Target Nullifier maxCtr)).bind
    fun tbl =>
      (PMF.uniformOfFintype (Fin qHon → Key)).bind fun keys =>
        VoleVitH.realPVGame
          (redeemRelBool p prefixOfKey tbl.toVoleOracles)
          (fun x pw s =>
            ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype HOut)
              ((p.vith tbl.toVoleOracles).prove x pw.2) s)
          (memoize fun _ => PMF.uniformOfFintype HOut) []
          (def2PVProg p prefixOfKey tbl.toVoleOracles keys vithVerify A)

/-- Negative witness showing `romDef2StrongGame` is non-vacuously winnable (`= 1`) when the proof
verifier trivially accepts every proof (`verify _ _ = pure true`). -/
private example :
    let p : VoleIhatParams Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
      { sys := ⟨pure ((), ()), fun _ _ => (), fun _ _ => pure (some ()), fun _ => pure ()⟩
        validPK := fun _ => true
        keyGen_validPK := fun _ _ => rfl
        maxAnchorsCap := none
        maxShowsCap := some 1
        vith := fun O =>
          ⟨RedeemRel (fun _ => true) (some 1) none (fun _ _ => ()) O,
           fun _ _ => pure none, fun _ _ => pure true⟩
        vith_rel := fun _ _ _ => Iff.rfl }
    let vithVerify : RedeemInstance Unit Unit Unit Unit → Unit →
        OracleComp (fun _ : Unit => Unit) Bool := fun _ _ => pure true
    let t : Def2Tuple (voleIhatTypes Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit) :=
      { policy := [()], ctxIss := (), ctxRed := (), chal := (), bound := 1, proof := ((), ()) }
    let A : RomDef2Adversary Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
      (ProbOracleComp.query
        (spec := (fun _ : Unit => Unit) ⊕ₒ
          romDef2Reply Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit)
        (Sum.inr (Sum.inr Def2Query.keyGen)) >>= fun _ => pure [t] :
        ProbOracleComp ((fun _ : Unit => Unit) ⊕ₒ
          romDef2Reply Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit) _)
    Game.succProbability (romDef2StrongGame p id 1 0 vithVerify A) = 1 := by
  intro p vithVerify t A
  have hAcc : def2AcceptStrongList [()] ([] : List (Def2IssueRecord
      (voleIhatTypes Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit))) [] [t] true = true := by
    have hNoMatch : ¬ HasInjectiveMatch ([] : List (Def2IssueRecord
        (voleIhatTypes Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit))) [t] :=
      fun ⟨f, _⟩ => (f ⟨0, by decide⟩).1.elim0
    simp [def2AcceptStrongList, t, hNoMatch]
  have hInner : ∀ (tbl : VoleOracleTables Unit Unit Unit Unit Unit Unit 1) (keys : Fin 0 → Unit),
      VoleVitH.realPVGame (redeemRelBool p id tbl.toVoleOracles)
        (fun x pw s =>
          ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype Unit)
            ((p.vith tbl.toVoleOracles).prove x pw.2) s)
        (memoize fun _ => PMF.uniformOfFintype Unit) []
        (def2PVProg p id tbl.toVoleOracles keys vithVerify A) = PMF.pure true := fun tbl keys => by
    rw [VoleVitH.realPVGame, def2PVProg]
    dsimp only [A]
    rw [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query,
      ProbOracleComp.simulateState_pure, StateT.run_bind]
    simp only [StateT.run_pure]
    have hCond : t.policy.Nodup ∧ 1 ≤ t.bound ∧ t.bound ≤ 1 := by simp [t]
    simp [def2PVStep, p, verifyOutputsPV, verifyOutputsPV.go, liftVerifyToPV, vithVerify,
      validPolicyList, voleValidBound, StateT.run, ProbOracleComp.runWith_pure,
      OracleComp.interpret_pure, hCond, hAcc]
  simp [Game.succProbability, romDef2StrongGame, hInner, PMF.bind_const]

end RomDef2Model

/-! ### Explicit Lazy-RO Salted-UOV Forger Reductions and Call Bounds -/

section ForgerDefs

variable {PK SK Target Preimage Key Prefix ComDigest Salt Context Challenge Nullifier Proof
  HQ HOut SimState : Type}

/-- Lazy random-oracle step inside `ProbComp`: returns the cached reply if present, otherwise
draws uniformly from `β` and prepends `(q, y)`. -/
noncomputable def lazyLookupOrSample {α β : Type} [DecidableEq α] [Fintype β] [Nonempty β]
    (q : α) (cache : List (α × β)) : ProbComp (β × List (α × β)) :=
  match cache.lookup q with
  | some y => pure (y, cache)
  | none => do
    let y ← ProbComp.uniform β
    return (y, (q, y) :: cache)

/-- State threaded by `def2SaltedForger` and `def2SaltedForgerSharp`: tracks simulator state,
generated anchors (`none` secret key at target index `aStar`), honest metadata, messages signed at
`aStar`, recorded `Tag` entries `tagLog`, and lazy random-oracle caches for `Com`, `Derive`, and
`nfHon`. -/
structure Def2ForgerState (SimState PK SK Key ComDigest Salt Context Target Nullifier : Type) where
  /-- Current simulator state `st_Sim`. -/
  simState : SimState
  /-- Generated anchors `(pk, some sk)` or `(pkStar, none)` at target index `aStar`. -/
  anchors : List (PK × Option SK)
  /-- Public metadata `(pk, ctxIss)` for each `OHonestIssue`. -/
  honMeta : List (PK × Context)
  /-- Messages `(c, ctxIss)` submitted to `OIssue` at target anchor `aStar`. -/
  signedAtStar : List (ComDigest × Context)
  /-- Recorded `Tag` entries `(((c, ctxIss), salt), t)` observed during `A`'s interaction. -/
  tagLog : List (((ComDigest × Context) × Salt) × Target)
  /-- Lazy cache for `Com : Key → ComDigest`. -/
  comCache : List (Key × ComDigest)
  /-- Lazy cache for `Derive : Key × Context × ℕ → Nullifier` (for counters `< maxCtr`). -/
  deriveCache : List ((Key × Context × ℕ) × Nullifier)
  /-- Lazy cache for `nfHon : ℕ × Context × ℕ → Nullifier` (for indices `< qHon`, `< maxCtr`). -/
  nfHonCache : List ((ℕ × Context × ℕ) × Nullifier)

/-- Single query step of `def2SaltedForger` and `def2SaltedForgerSharp` against
`ROMSignature.ForgerSpec (ComDigest × Context) ((ComDigest × Context) × Salt)
(Salt × Option Preimage) Target`. When `recordTagOnNone = true`, an `OIssue` call on the target
anchor `aStar` returning `none` makes one `Hash` query to record its `Tag` entry in `tagLog`. -/
noncomputable def def2SaltedForgerStep [DecidableEq PK] [DecidableEq Key]
    [Fintype ComDigest] [Nonempty ComDigest] [Fintype Salt] [Nonempty Salt] [DecidableEq Context]
    [Fintype Nullifier] [Nonempty Nullifier] [Inhabited Nullifier]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut) (maxCtr qHon : ℕ)
    (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
      SimState)
    (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
      OracleComp (fun _ : HQ => HOut) Bool)
    (pkStar : PK) (aStar : ℕ) (recordTagOnNone : Bool)
    (q : HQ ⊕ RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof) :
    StateT (Def2ForgerState SimState PK SK Key ComDigest Salt Context Target Nullifier)
      (ProbOracleComp (ROMSignature.ForgerSpec (ComDigest × Context)
        ((ComDigest × Context) × Salt) (Salt × Option Preimage) Target))
      (((fun _ : HQ => HOut) ⊕ₒ
        romDef2Reply PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
          Proof) q) := fun st =>
  let spec := ROMSignature.ForgerSpec (ComDigest × Context) ((ComDigest × Context) × Salt)
    (Salt × Option Preimage) Target
  match q with
  | .inl hq => do
    let ((y, _), s') ← ProbOracleComp.sample ((sim.simH hq).run st.simState)
    return (y, { st with simState := s' })
  | .inr (.inl (.com k)) => do
    let (c, cc) ← ProbOracleComp.sample (lazyLookupOrSample k st.comCache)
    return (c, { st with comCache := cc })
  | .inr (.inl (.tag c salt ctx)) => do
    let t : Target ← ProbOracleComp.query (spec := spec) (Sum.inr ((c, ctx), salt))
    return (t, { st with tagLog := (((c, ctx), salt), t) :: st.tagLog })
  | .inr (.inl (.derive k ctx ctr)) =>
    if ctr < maxCtr then do
      let (nf, dc) ← ProbOracleComp.sample (lazyLookupOrSample (k, ctx, ctr) st.deriveCache)
      return (nf, { st with deriveCache := dc })
    else pure (default, st)
  | .inr (.inr .keyGen) =>
    if st.anchors.length = aStar then
      pure (pkStar, { st with anchors := st.anchors ++ [(pkStar, none)] })
    else do
      let kp ← ProbOracleComp.sample p.sys.keyGen
      return (kp.1, { st with anchors := st.anchors ++ [(kp.1, some kp.2)] })
  | .inr (.inr (.issue i ctxIss c)) =>
    match st.anchors[i]? with
    | none => pure (none, st)
    | some (pkI, none) => do
      let (salt, s?) : Salt × Option Preimage ←
        ProbOracleComp.query (spec := spec) (Sum.inl (c, ctxIss))
      let log' ←
        match s? with
        | some s => pure ((((c, ctxIss), salt), p.sys.eval pkI s) :: st.tagLog)
        | none =>
          if recordTagOnNone then do
            let t : Target ← ProbOracleComp.query (spec := spec) (Sum.inr ((c, ctxIss), salt))
            pure ((((c, ctxIss), salt), t) :: st.tagLog)
          else pure st.tagLog
      return (s?.map (salt, ·),
        { st with signedAtStar := (c, ctxIss) :: st.signedAtStar, tagLog := log' })
    | some (_, some sk) => do
      let salt ← ProbOracleComp.sample (ProbComp.uniform Salt)
      let t : Target ← ProbOracleComp.query (spec := spec) (Sum.inr ((c, ctxIss), salt))
      let s? ← ProbOracleComp.sample (p.sys.invert sk t)
      return (s?.map (salt, ·), { st with tagLog := (((c, ctxIss), salt), t) :: st.tagLog })
  | .inr (.inr (.honestIssue i ctxIss)) =>
    match st.anchors[i]? with
    | none => pure ((), st)
    | some (pkI, _) => pure ((), { st with honMeta := st.honMeta ++ [(pkI, ctxIss)] })
  | .inr (.inr (.honestRedeem h P ctxRed chal Bd ctr)) =>
    match st.honMeta[h]? with
    | some (pkI, ctxIss) =>
      if validPolicyList p.validPK p.maxAnchorsCap P && decide (pkI ∈ P) &&
          voleValidBound p.maxShowsCap Bd && decide (ctr < Bd) then do
        let (nf, nc) ←
          if h < qHon then
            if ctr < maxCtr then
              ProbOracleComp.sample (lazyLookupOrSample (h, ctxRed, ctr) st.nfHonCache)
            else pure (default, st.nfHonCache)
          else pure (default, st.nfHonCache)
        let x : RedeemInstance PK Context Challenge Nullifier := ⟨P, nf, ctxIss, ctxRed, chal, Bd⟩
        let (pf?, s₁) ← ProbOracleComp.sample ((sim.simP x).run st.simState)
        match pf? with
        | none => return (none, { st with simState := s₁, nfHonCache := nc })
        | some pf => do
          let (_, s₂) ← ProbOracleComp.sample (runVerifySimH sim vithVerify x pf s₁)
          return (some (nf, pf), { st with simState := s₂, nfHonCache := nc })
      else pure (none, st)
    | none => pure (none, st)

/-- Interpret an `ExtQuery` computation using lazy `(comCache, deriveCache)` and the
`ROMSignature` hash oracle `.inr` for `Tag`. -/
noncomputable def liftExtToForgerLazy [DecidableEq Key] [Fintype ComDigest] [Nonempty ComDigest]
    [DecidableEq Context] [Fintype Nullifier] [Nonempty Nullifier] [Inhabited Nullifier]
    {Preimage : Type} (maxCtr : ℕ) {α : Type}
    (prog : ProbOracleComp (extReply Key ComDigest Salt Context Target Nullifier) α) :
    StateT (List (Key × ComDigest) × List ((Key × Context × ℕ) × Nullifier))
      (ProbOracleComp (ROMSignature.ForgerSpec (ComDigest × Context)
        ((ComDigest × Context) × Salt) (Salt × Option Preimage) Target)) α :=
  ProbOracleComp.simulateState (fun q (cc, dc) =>
    match q with
    | .com k => do
      let (c, cc') ← ProbOracleComp.sample (lazyLookupOrSample k cc)
      return (c, (cc', dc))
    | .tag c salt ctx => do
      let t ← ProbOracleComp.query
        (spec := ROMSignature.ForgerSpec (ComDigest × Context) ((ComDigest × Context) × Salt)
          (Salt × Option Preimage) Target)
        (Sum.inr ((c, ctx), salt))
      return (t, (cc, dc))
    | .derive k ctx ctr =>
      if ctr < maxCtr then do
        let (nf, dc') ← ProbOracleComp.sample (lazyLookupOrSample (k, ctx, ctr) dc)
        return (nf, (cc, dc'))
      else pure (default, (cc, dc))) prog

/-- Post-extraction forgery finder (Theorem 1A) written over `ExtQuery`: runs `Ext.extract` on each
output tuple, queries `Tag(w.com, w.salt, t.ctxIss)`, and returns the first unsigned valid
`saltedScheme` forgery under `pkStar`. -/
def extractAndFindForgeryCore [DecidableEq PK] [DecidableEq ComDigest] [DecidableEq Context]
    [DecidableEq Target] [Inhabited ComDigest] [Inhabited Salt] [Inhabited Context]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut)
    (Ext : VitHExtractor SimState (RedeemInstance PK Context Challenge Nullifier)
      (RedeemWitness Key Preimage ComDigest Salt) Proof Key ComDigest Salt Context Target
      Nullifier)
    (pkStar : PK) (simSt : SimState) (signedAtStar : List (ComDigest × Context)) :
    List (Def2Tuple (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof)) →
      ProbOracleComp (extReply Key ComDigest Salt Context Target Nullifier)
        ((ComDigest × Context) × (Salt × Option Preimage))
  | [] => pure ((default, default), (default, none))
  | t :: rest => do
    let x : RedeemInstance PK Context Challenge Nullifier :=
      ⟨t.policy, t.proof.1, t.ctxIss, t.ctxRed, t.chal, t.bound⟩
    let w? ← Ext.extract simSt x t.proof.2
    match w? with
    | none => extractAndFindForgeryCore p Ext pkStar simSt signedAtStar rest
    | some w => do
      let tagVal ← ProbOracleComp.query
        (spec := extReply Key ComDigest Salt Context Target Nullifier)
        (.tag w.com w.salt t.ctxIss)
      let goodHere : Bool :=
        match t.policy[w.anchorIdx]? with
        | some pkI =>
          decide (pkI = pkStar) && decide (p.sys.eval pkStar w.preimage = tagVal) &&
            !signedAtStar.contains (w.com, t.ctxIss)
        | none => false
      if goodHere then return ((w.com, t.ctxIss), (w.salt, some w.preimage))
      else extractAndFindForgeryCore p Ext pkStar simSt signedAtStar rest

/-- Sharp post-extraction forgery finder (Theorem 1B) written over `ExtQuery`: runs `Tag`-free
`CExt.candidates` on each output tuple and checks candidates solely against the pre-extraction
`tagLog`, making zero `Tag` queries. -/
def extractAndFindForgerySharpCore [DecidableEq PK] [DecidableEq ComDigest] [DecidableEq Salt]
    [DecidableEq Context] [DecidableEq Target] [Inhabited ComDigest] [Inhabited Salt]
    [Inhabited Context]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut)
    (CExt : VitHCandidateExtractor SimState (RedeemInstance PK Context Challenge Nullifier)
      (RedeemWitness Key Preimage ComDigest Salt) Proof Key ComDigest Salt Context Target
      Nullifier)
    (pkStar : PK) (simSt : SimState) (signedAtStar : List (ComDigest × Context))
    (tagLog : List (((ComDigest × Context) × Salt) × Target)) :
    List (Def2Tuple (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof)) →
      ProbOracleComp (extReply Key ComDigest Salt Context Target Nullifier)
        ((ComDigest × Context) × (Salt × Option Preimage))
  | [] => pure ((default, default), (default, none))
  | t :: rest => do
    let x : RedeemInstance PK Context Challenge Nullifier :=
      ⟨t.policy, t.proof.1, t.ctxIss, t.ctxRed, t.chal, t.bound⟩
    let ws ← CExt.candidates simSt x t.proof.2
    let hit? := ws.find? fun w =>
      match t.policy[w.anchorIdx]?, tagLog.lookup ((w.com, t.ctxIss), w.salt) with
      | some pkI, some tagVal =>
        decide (pkI = pkStar) && decide (p.sys.eval pkStar w.preimage = tagVal) &&
          !signedAtStar.contains (w.com, t.ctxIss)
      | _, _ => false
    match hit? with
    | some w => pure ((w.com, t.ctxIss), (w.salt, some w.preimage))
    | none => extractAndFindForgerySharpCore p CExt pkStar simSt signedAtStar tagLog rest

/-- Shared template for `def2SaltedForger` and `def2SaltedForgerSharp`: guesses target anchor
`aStar < B.qKeyGen`, simulates `A` via `def2SaltedForgerStep` with lazy `(Com, Derive, nfHon)`
caches, and runs `postCore` through `liftExtToForgerLazy`. -/
noncomputable def def2SaltedForgerOfCore [DecidableEq PK] [DecidableEq Key]
    [Fintype ComDigest] [Nonempty ComDigest] [Fintype Salt] [Nonempty Salt] [DecidableEq Context]
    [Fintype Nullifier] [Nonempty Nullifier] [Inhabited Nullifier]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut) (maxCtr : ℕ) (B : RomDef2Budgets)
    (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
      SimState)
    (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
      OracleComp (fun _ : HQ => HOut) Bool)
    (A : RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut)
    (recordTagOnNone : Bool)
    (postCore : PK → SimState → List (ComDigest × Context) →
      List (((ComDigest × Context) × Salt) × Target) →
      List (Def2Tuple (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge Nullifier
        Proof)) →
      ProbOracleComp (extReply Key ComDigest Salt Context Target Nullifier)
        ((ComDigest × Context) × (Salt × Option Preimage))) :
    PK → ProbOracleComp (ROMSignature.ForgerSpec (ComDigest × Context)
      ((ComDigest × Context) × Salt) (Salt × Option Preimage) Target)
      ((ComDigest × Context) × (Salt × Option Preimage)) := fun pkStar => do
  let aStar ← ProbOracleComp.sample (ProbComp.unifFin (B.qKeyGen - 1))
  let (outs, st) ← (ProbOracleComp.simulateState
    (def2SaltedForgerStep p maxCtr B.qHon sim vithVerify pkStar aStar.val recordTagOnNone)
    A).run ⟨sim.init, [], [], [], [], [], [], []⟩
  Prod.fst <$> (liftExtToForgerLazy maxCtr
    (postCore pkStar st.simState st.signedAtStar st.tagLog outs)).run (st.comCache, st.deriveCache)

/-- **Explicit Salted-UOV Forger (`def2SaltedForger`)** for `saltedScheme p.sys Salt` on message
space `M = ComDigest × Context`: guesses the forged anchor index `aStar < B.qKeyGen`, simulates
Game `G_2` lazily with `pkStar` embedded at `aStar`, runs `Ext` on all output tuples, and outputs
any fresh UOV forgery for `pkStar`. Makes at most `B.qIssue` signing queries and
`B.qTag + B.qIssue + B.kMax * Ext.qTagPerCall + B.kMax` direct hash queries. -/
noncomputable def def2SaltedForger [DecidableEq PK] [DecidableEq Key]
    [DecidableEq ComDigest] [Fintype ComDigest] [Nonempty ComDigest] [Inhabited ComDigest]
    [Fintype Salt] [Nonempty Salt] [Inhabited Salt]
    [DecidableEq Context] [Inhabited Context] [DecidableEq Target]
    [Fintype Nullifier] [Nonempty Nullifier] [Inhabited Nullifier]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut) (maxCtr : ℕ) (B : RomDef2Budgets)
    (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
      SimState)
    (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
      OracleComp (fun _ : HQ => HOut) Bool)
    (Ext : VitHExtractor SimState (RedeemInstance PK Context Challenge Nullifier)
      (RedeemWitness Key Preimage ComDigest Salt) Proof Key ComDigest Salt Context Target
      Nullifier)
    (A : RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) :
    PK → ProbOracleComp (ROMSignature.ForgerSpec (ComDigest × Context)
      ((ComDigest × Context) × Salt) (Salt × Option Preimage) Target)
      ((ComDigest × Context) × (Salt × Option Preimage)) :=
  def2SaltedForgerOfCore p maxCtr B sim vithVerify A false fun pkStar simSt signed _ outs =>
    extractAndFindForgeryCore p Ext pkStar simSt signed outs

/-- **Explicit Sharp Salted-UOV Forger (`def2SaltedForgerSharp`)**: uses `Tag`-free
`CExt.candidates` and tests candidates only against `tagLog` recorded during `A`'s interaction,
shrinking the direct hash budget to `B.qTag + B.qIssue` (with at most `B.qIssue` signing queries).
-/
noncomputable def def2SaltedForgerSharp [DecidableEq PK] [DecidableEq Key]
    [DecidableEq ComDigest] [Fintype ComDigest] [Nonempty ComDigest] [Inhabited ComDigest]
    [DecidableEq Salt] [Fintype Salt] [Nonempty Salt] [Inhabited Salt]
    [DecidableEq Context] [Inhabited Context] [DecidableEq Target]
    [Fintype Nullifier] [Nonempty Nullifier] [Inhabited Nullifier]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut) (maxCtr : ℕ) (B : RomDef2Budgets)
    (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
      SimState)
    (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
      OracleComp (fun _ : HQ => HOut) Bool)
    (CExt : VitHCandidateExtractor SimState (RedeemInstance PK Context Challenge Nullifier)
      (RedeemWitness Key Preimage ComDigest Salt) Proof Key ComDigest Salt Context Target
      Nullifier)
    (A : RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) :
    PK → ProbOracleComp (ROMSignature.ForgerSpec (ComDigest × Context)
      ((ComDigest × Context) × Salt) (Salt × Option Preimage) Target)
      ((ComDigest × Context) × (Salt × Option Preimage)) :=
  def2SaltedForgerOfCore p maxCtr B sim vithVerify A true fun pkStar simSt signed tagLog outs =>
    extractAndFindForgerySharpCore p CExt pkStar simSt signed tagLog outs

end ForgerDefs

end Cslib.Crypto.AnonymousToken.VoleIHAT
