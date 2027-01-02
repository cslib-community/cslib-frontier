/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Games
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ForkingReduction
public import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Probability.IID

/-!
# Trapdoor-Free Reduction Game Components for Salted Traceable Ring Signatures

Transparently exposed (`@[expose]`) building blocks of the trapdoor-free reduction games
`saltedTrsForgeDLogGame` (`Forge`), `saltedTrsExculpDLogGame` (`Exculp`), and
`saltedTrsAnonDDHGame` (`Anon`), defined once here and shared by the public reduction modules and
their `Internal/` proofs:

* Two-channel oracle interface: `SaltedTRSSignReq`, `TrsTwoChan`, `plantTag`, `routeToTwoChan`,
  `trsSimSlope`, and the forking bridge `trsForkSigner` / `trsForkCoins` / `trsForkPMF`.
* Forking DLog bodies: `forgeTwoChanLoop` / `forgeCheck` / `extractDLogFromFork` /
  `forgeDLogOfSalt` (unforgeability) and `exculpTwoChanLoop` / `exculpCheck` / `extractExculpDLog` /
  `exculpDLogOfSalt` (exculpability).
* DDH distinguisher body: `simSigPMF`, `ddhTagStep`, `ddhOracleHandler`, `anonDDHPostLoop`,
  `anonDDHPreLoop`, and `anonDDHOfSalt` (anonymity).
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped Probability

/-- Generic signing request for the two-channel HVZK simulation engine. -/
@[ext] public structure SaltedTRSSignReq (Issue M G : Type) (n : ℕ) : Type where
  /-- Issue tag `L = (issue, ring)`. -/
  tag : SaltedTRSTag Issue G n
  /-- Signer index inside `tag.ring`. -/
  signer : Fin n
  /-- Message being signed. -/
  msg : M

/-! ### Two-Channel Oracle Interface and Forking Bridge -/

section TwoChanFork

variable {Issue M G CandM CandT CandZ Log : Type} {q n : ℕ}
  [DecidableEq Issue] [DecidableEq M] [AddCommGroup G] [DecidableEq G]
  [Module (ZMod q) G] [Fact q.Prime]

/-- Two-channel oracle specification: `.inl req` returns a signature, `.inr ch` returns a challenge
scalar `ZMod q`. -/
public abbrev TrsTwoChan (Issue M G : Type) (q n : ℕ) :
    SaltedTRSSignReq Issue M G n ⊕ SaltedTRSChalQuery Issue M G n → Type :=
  (fun _ : SaltedTRSSignReq Issue M G n => SaltedTRSSig G q n) ⊕ₒ
    (fun _ : SaltedTRSChalQuery Issue M G n => ZMod q)

/-- `Fintype` instance on the two-channel response family `TrsTwoChan Issue M G q n`. -/
public instance instFintypeTrsTwoChan [Fintype G] :
    ∀ r : SaltedTRSSignReq Issue M G n ⊕ SaltedTRSChalQuery Issue M G n,
      Fintype (TrsTwoChan Issue M G q n r)
  | .inl _ => instFintypeSaltedTRSSig
  | .inr _ => inferInstanceAs (Fintype (ZMod q))

/-- `ForkingReduction.Signer` matching `trsSimSignHandler` using presampled `SaltedTRSSimCoins`. -/
@[expose] public def trsForkSigner (g : G)
    (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G)
    (slopeOf : SaltedTRSSignReq Issue M G n → G)
    (mkLog : SaltedTRSSignReq Issue M G n → Log) :
    ForkingReduction.Signer (SaltedTRSSignReq Issue M G n) (SaltedTRSSig G q n)
      (SaltedTRSChalQuery Issue M G n) (ZMod q) Log (SaltedTRSSimCoins q n) where
  fallback := ⟨0, 0⟩
  step sim req :=
    let a1 := slopeOf req
    let sig : SaltedTRSSig G q n := ⟨a1, sim.chal, sim.resp⟩
    let ch : SaltedTRSChalQuery Issue M G n :=
      ⟨req.tag, req.msg, a1, trsCommitG g req.tag sig,
        trsCommitH (tagBase req.tag) (msgBase req.tag req.msg) sig⟩
    (sig, some (ch, ∑ i : Fin n, sim.chal i, mkLog req))

/-- Presampled coin distribution `(advCoins, simSamples)` for `Forking.fork`. -/
@[expose] public noncomputable def trsForkCoins [Fintype G]
    (prog : ProbOracleComp (TrsTwoChan Issue M G q n) (CandM × (CandT × CandZ)))
    (numCalls : ℕ) : PMF (ProbOracleComp.Coins prog × List (SaltedTRSSimCoins q n)) :=
  (ProbOracleComp.coinLaw prog).bind fun ω =>
    ((Probability.PMF.iid (PMF.uniformOfFintype (SaltedTRSSimCoins q n)) numCalls).map
      List.ofFn).map fun samples => (ω, samples)

/-- Forking probability of `trsForkSigner` and `kappa` on `prog` with `qH` challenge queries and
`qS + qH` total presampled signing coins. -/
@[expose] public noncomputable def trsForkPMF [Fintype G]
    (g : G) (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G)
    (slopeOf : SaltedTRSSignReq Issue M G n → G) (mkLog : SaltedTRSSignReq Issue M G n → Log)
    (κ : ForkingReduction.Check CandM CandT (ZMod q) CandZ (SaltedTRSChalQuery Issue M G n) Log)
    (prog : ProbOracleComp (TrsTwoChan Issue M G q n) (CandM × (CandT × CandZ)))
    (qS qH : ℕ) :
    PMF (Option (Fin (qH + 1) ×
      ((Option ℕ × ForkingReduction.Outcome CandM CandT (ZMod q) CandZ) ×
        List (SaltedTRSChalQuery Issue M G n)) ×
      ((Option ℕ × ForkingReduction.Outcome CandM CandT (ZMod q) CandZ) ×
        List (SaltedTRSChalQuery Issue M G n)))) :=
  Forking.fork (trsForkCoins prog (qS + qH))
    (OracleComp.forkingAlgorithm (0 : ZMod q) (qH + 1) fun p =>
      ForkingReduction.program (trsForkSigner g tagBase msgBase slopeOf mkLog) κ
        (ProbOracleComp.fixCoins prog p.1) p.2)
end TwoChanFork

section Plant

variable {Salt Issue M G : Type} {q n : ℕ}
  [Fintype Salt] [DecidableEq Salt] [Fintype Issue] [DecidableEq Issue]
  [Fintype M] [DecidableEq M] [Fintype G] [DecidableEq G] [Nonempty G] [NeZero q]

/-- Replace all tag-base outputs `(a, inl (inl tag))` by `(f1 tag, f2 tag)`. -/
@[expose] public def plantTag (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSTag Issue G n → G) (f₂ : SaltedTRSTag Issue G n → ZMod q) :
    SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q
  | (a', .inl (.inl tag)) => if a' = a then (f₁ tag, f₂ tag) else H₀ (a', .inl (.inl tag))
  | d => H₀ d
end Plant

section Route

variable {Salt Issue M G : Type} {q n : ℕ}
  [DecidableEq Salt] [DecidableEq Issue] [DecidableEq M]
  [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G]

/-- Route a single `SaltedTRSDomain` call to the right channel of `TrsTwoChan` on `(a, inr ch)`
and to `Hbase` everywhere else. -/
@[expose] public def routeToTwoChan (a : Salt)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) :
    SaltedTRSDomain Salt Issue M G n →
      ProbOracleComp (TrsTwoChan Issue M G q n) (SaltedTRSOut G q)
  | (a', .inr ch) =>
    if a' = a then
      (fun c => (f₁ ch, c)) <$>
        ProbOracleComp.query (Sum.inr ch : SaltedTRSSignReq Issue M G n ⊕ _)
    else pure (Hbase (a', .inr ch))
  | d => pure (Hbase d)

/-- Secret-key-free slope computation `alpha_j^(-1) * (h1 tag * pk_j - a0)`. -/
@[expose] public def trsSimSlope [Fact q.Prime] (h1 : SaltedTRSTag Issue G n → ZMod q)
    (msgBase : SaltedTRSTag Issue G n → M → G) (req : SaltedTRSSignReq Issue M G n) : G :=
  (trsPoint q req.signer)⁻¹ • (h1 req.tag • req.tag.ring req.signer - msgBase req.tag req.msg)
end Route

/-! ### Forking DLog and DDH Reduction Bodies -/

section ReductionBodies

variable {Salt Issue M G State : Type} {q n : ℕ}
  [DecidableEq Salt] [DecidableEq Issue] [DecidableEq M]
  [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

/-- Placeholder challenge query for aborted forking-reduction runs. -/
@[expose] public def trsEmptyChal (i₀ : Issue) (m₀ : M) : SaltedTRSChalQuery Issue M G n :=
  ⟨⟨i₀, fun _ => 0⟩, m₀, 0, fun _ => 0, fun _ => 0⟩

/-- Placeholder signature for aborted forking-reduction runs. -/
@[expose] public def trsEmptySig : SaltedTRSSig G q n := ⟨0, fun _ => 0, fun _ => 0⟩

/-- Two-channel loop driving the trapdoor-free unforgeability forking reduction on the fixed
re-randomized `ring`. -/
@[expose] public def forgeTwoChanLoop (i₀ : Issue) (m₀ : M) (g : G) (a : Salt) (ring : Fin n → G)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSForgeOnline Salt Issue M G State q n) :
    ℕ → Option (State × SaltedTRSSig G q n) →
      ProbOracleComp (TrsTwoChan Issue M G q n)
        (Option (Issue × M) × (SaltedTRSChalQuery Issue M G n × SaltedTRSSig G q n))
  | 0, st => do
    match ← ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) (B ⟨a, ring, st⟩) with
    | .sign _ _ _ _ => pure (none, (trsEmptyChal i₀ m₀, trsEmptySig))
    | .forge issue m sig =>
      let tag : SaltedTRSTag Issue G n := ⟨issue, ring⟩
      let ch : SaltedTRSChalQuery Issue M G n :=
        ⟨tag, m, sig.a1, trsCommitG g tag sig,
          trsCommitH (trsTagBase Hbase a tag) (trsMsgBase Hbase a tag m) sig⟩
      pure (some (issue, m), (ch, sig))
  | r + 1, st => do
    match ← ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) (B ⟨a, ring, st⟩) with
    | .forge issue m sig =>
      let tag : SaltedTRSTag Issue G n := ⟨issue, ring⟩
      let ch : SaltedTRSChalQuery Issue M G n :=
        ⟨tag, m, sig.a1, trsCommitG g tag sig,
          trsCommitH (trsTagBase Hbase a tag) (trsMsgBase Hbase a tag m) sig⟩
      pure (some (issue, m), (ch, sig))
    | .sign issue j m st' => do
      let sig ← ProbOracleComp.query
        (Sum.inl ⟨⟨issue, ring⟩, j, m⟩ : SaltedTRSSignReq Issue M G n ⊕ _)
      forgeTwoChanLoop i₀ m₀ g a ring Hbase f₁ B r (some (st', sig))

/-- Final acceptance and freshness check for the unforgeability forking reduction. -/
@[expose] public def forgeCheck (g : G) (ring : Fin n → G) (tagBase : SaltedTRSTag Issue G n → G)
    (msgBase : SaltedTRSTag Issue G n → M → G) :
    ForkingReduction.Check (Option (Issue × M)) (SaltedTRSChalQuery Issue M G n) (ZMod q)
      (SaltedTRSSig G q n) (SaltedTRSChalQuery Issue M G n) (Issue × M) where
  point _ ch := ch
  accepts cm ch c sig :=
    match cm with
    | none => false
    | some (issue, m) =>
      let tag : SaltedTRSTag Issue G n := ⟨issue, ring⟩
      decide (ch = ⟨tag, m, sig.a1, trsCommitG g tag sig,
        trsCommitH (tagBase tag) (msgBase tag m) sig⟩ ∧ ∑ i : Fin n, sig.chal i = c)
  fresh _ ch log := decide ((ch.tag.issue, ch.msg) ∉ log)

/-- Extract `x_k - r k` at the first coordinate `k` where two forked signatures differ. -/
@[expose] public def extractDLogFromFork (r : Fin n → ZMod q)
    (sig₁ sig₂ : SaltedTRSSig G q n) : Option (ZMod q) :=
  ((List.finRange n).find? fun i => decide (sig₁.chal i ≠ sig₂.chal i)).map fun i =>
    (sig₁.resp i - sig₂.resp i) * (sig₂.chal i - sig₁.chal i)⁻¹ - r i

/-- Per-sample trapdoor-free DLog extraction PMF inside `saltedTrsForgeDLogGame`. -/
@[expose] public noncomputable def forgeForkExtract [Fintype G] (i₀ : Issue) (m₀ : M) (g : G)
    (qSign T : ℕ) (B : SaltedTRSForgeOnline Salt Issue M G State q n)
    (a : Salt) (xStar : ZMod q) (r : Fin n → ZMod q)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 h1s : SaltedTRSTag Issue G n → ZMod q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) : PMF Bool :=
  let ring : Fin n → G := fun j => xStar • g + r j • g
  let Hbase := plantTag a H₀ (fun t => h1 t • g) h1s
  let prog := forgeTwoChanLoop i₀ m₀ g a ring Hbase f₁ B qSign none
  let κ := forgeCheck (q := q) g ring (trsTagBase Hbase a) (trsMsgBase Hbase a)
  (trsForkPMF g (trsTagBase Hbase a) (trsMsgBase Hbase a)
    (trsSimSlope h1 (trsMsgBase Hbase a))
    (fun req => (req.tag.issue, req.msg)) κ prog qSign ((qSign + 1) * T)).map fun
      | none => false
      | some (_, ((_, o₁), _), ((_, o₂), _)) =>
        extractDLogFromFork r o₁.response o₂.response == some xStar

/-- Salt-indexed body of `saltedTrsForgeDLogGame`. -/
@[expose] public noncomputable def forgeDLogOfSalt [Fintype Salt] [Fintype Issue] [Fintype M]
    [Fintype G] {P : ℕ} (i₀ : Issue) (m₀ : M) (g : G) (qSign T : ℕ)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSForgeOnline Salt Issue M G State q n) (a : Salt) : PMF Bool :=
  (Probability.PMF.uniformOfFintype (ZMod q)).bind fun xStar =>
    (Probability.PMF.uniformOfFintype (Fin n → ZMod q)).bind fun r =>
      O.toPMF.bind fun H₀ =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
          (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
            (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
              forgeForkExtract i₀ m₀ g qSign T B a xStar r H₀ h1 h1s f₁

/-- Two-channel loop driving the trapdoor-free exculpability forking reduction. -/
@[expose] public def exculpTwoChanLoop (i₀ : Issue) (m₀ : M) (g : G) (a : Salt) (pkStar : G)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) :
    ℕ → List (SaltedTRSTag Issue G n × M) → Option (State × SaltedTRSSig G q n) →
      ProbOracleComp (TrsTwoChan Issue M G q n)
        (Option (SaltedTRSTag Issue G n × Fin n × M) ×
          (SaltedTRSChalQuery Issue M G n × SaltedTRSSig G q n))
  | 0, log, st => do
    match ← ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) (B ⟨a, pkStar, st⟩) with
    | .sign _ _ _ _ => pure (none, (trsEmptyChal i₀ m₀, trsEmptySig))
    | .frame tag iStar m₁ sig₁ m₂ sig₂ =>
      let (m, sig) := if (tag, m₁) ∉ log then (m₁, sig₁) else (m₂, sig₂)
      let ch : SaltedTRSChalQuery Issue M G n :=
        ⟨tag, m, sig.a1, trsCommitG g tag sig,
          trsCommitH (trsTagBase Hbase a tag) (trsMsgBase Hbase a tag m) sig⟩
      pure (some (tag, iStar, m), (ch, sig))
  | r + 1, log, st => do
    match ← ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) (B ⟨a, pkStar, st⟩) with
    | .frame tag iStar m₁ sig₁ m₂ sig₂ =>
      let (m, sig) := if (tag, m₁) ∉ log then (m₁, sig₁) else (m₂, sig₂)
      let ch : SaltedTRSChalQuery Issue M G n :=
        ⟨tag, m, sig.a1, trsCommitG g tag sig,
          trsCommitH (trsTagBase Hbase a tag) (trsMsgBase Hbase a tag m) sig⟩
      pure (some (tag, iStar, m), (ch, sig))
    | .sign tag iStar m st' =>
      if tag.ring iStar = pkStar then do
        let sig ← ProbOracleComp.query
          (Sum.inl ⟨tag, iStar, m⟩ : SaltedTRSSignReq Issue M G n ⊕ _)
        exculpTwoChanLoop i₀ m₀ g a pkStar Hbase f₁ B r ((tag, m) :: log) (some (st', sig))
      else pure (none, (trsEmptyChal i₀ m₀, trsEmptySig))

/-- Final acceptance and freshness check for the exculpability forking reduction. -/
@[expose] public def exculpCheck (g : G) (pkStar : G) (h1 : SaltedTRSTag Issue G n → ZMod q)
    (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G) :
    ForkingReduction.Check (Option (SaltedTRSTag Issue G n × Fin n × M))
      (SaltedTRSChalQuery Issue M G n) (ZMod q) (SaltedTRSSig G q n)
      (SaltedTRSChalQuery Issue M G n) (SaltedTRSTag Issue G n × M) where
  point _ ch := ch
  accepts cm ch c sig :=
    match cm with
    | none => false
    | some (tag, iStar, m) =>
      let a0 := msgBase tag m
      decide (tag.ring iStar = pkStar ∧
        ch = ⟨tag, m, sig.a1, trsCommitG g tag sig, trsCommitH (tagBase tag) a0 sig⟩ ∧
        ∑ i : Fin n, sig.chal i = c ∧
        trsTagPoint q a0 sig.a1 iStar = h1 tag • pkStar ∧
        ∀ j : Fin n, j ≠ iStar →
          trsLineEval q iStar j a0 (h1 tag • tag.ring j) ≠ h1 tag • pkStar)
  fresh _ ch log := decide ((ch.tag, ch.msg) ∉ log)

/-- Extract the discrete logarithm at the first coordinate where two forked signatures differ. -/
@[expose] public def extractExculpDLog (sig₁ sig₂ : SaltedTRSSig G q n) : Option (ZMod q) :=
  ((List.finRange n).find? fun i => decide (sig₁.chal i ≠ sig₂.chal i)).map fun i =>
    (sig₁.resp i - sig₂.resp i) * (sig₂.chal i - sig₁.chal i)⁻¹

/-- Per-sample trapdoor-free DLog extraction PMF inside `saltedTrsExculpDLogGame`. -/
@[expose] public noncomputable def exculpForkExtract [Fintype G] (i₀ : Issue) (m₀ : M) (g : G)
    (qSign T : ℕ) (B : SaltedTRSExculpOnline Salt Issue M G State q n)
    (a : Salt) (skStar : ZMod q)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 h1s : SaltedTRSTag Issue G n → ZMod q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) : PMF Bool :=
  let pkStar := skStar • g
  let Hbase := plantTag a H₀ (fun t => h1 t • g) h1s
  let prog := exculpTwoChanLoop i₀ m₀ g a pkStar Hbase f₁ B qSign [] none
  let κ := exculpCheck g pkStar h1 (trsTagBase Hbase a) (trsMsgBase Hbase a)
  (trsForkPMF g (trsTagBase Hbase a) (trsMsgBase Hbase a)
    (trsSimSlope h1 (trsMsgBase Hbase a))
    (fun req => (req.tag, req.msg)) κ prog qSign ((qSign + 1) * T)).map fun
      | none => false
      | some (_, ((_, o₁), _), ((_, o₂), _)) =>
        extractExculpDLog o₁.response o₂.response == some skStar

/-- Salt-indexed body of `saltedTrsExculpDLogGame`. -/
@[expose] public noncomputable def exculpDLogOfSalt [Fintype Salt] [Fintype Issue] [Fintype M]
    [Fintype G] {P : ℕ} (i₀ : Issue) (m₀ : M) (g : G) (qSign T : ℕ)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) (a : Salt) : PMF Bool :=
  (PMF.uniformOfFintype (ZMod q)).bind fun skStar =>
    O.toPMF.bind fun H₀ =>
      (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
          (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
            exculpForkExtract i₀ m₀ g qSign T B a skStar H₀ h1 h1s f₁

/-- One simulated signing step returning the simulated signature and updated `H_3` cache in
`PMF (SaltedTRSSig G q n × List (SaltedTRSChalQuery Issue M G n × ZMod q))`. -/
@[expose] public noncomputable def simSigPMF (g : G) (tag : SaltedTRSTag Issue G n) (m : M)
    (h a0 a1 : G) (c3 : List (SaltedTRSChalQuery Issue M G n × ZMod q)) :
    PMF (SaltedTRSSig G q n × List (SaltedTRSChalQuery Issue M G n × ZMod q)) :=
  (PMF.uniformOfFintype (SaltedTRSSimCoins q n)).map fun sim =>
    let sig : SaltedTRSSig G q n := ⟨a1, sim.chal, sim.resp⟩
    let ch : SaltedTRSChalQuery Issue M G n :=
      ⟨tag, m, a1, trsCommitG g tag sig, trsCommitH h a0 sig⟩
    (sig, (ch, ∑ i : Fin n, sim.chal i) :: c3)

/-- Challenge-index slot count `(qSign + 1) * (T + 1)` (strictly positive). -/
public abbrev anonTagSlots (qSign T : ℕ) : ℕ :=
  (qSign + 1) * (T + 1)

/-- Trapdoor-free lazy tag oracle: answers the `idxStar`-th distinct tag with `(Y, none)` and all
other distinct tags with fresh uniform `(r * g, some r)`. Never sees `y`. -/
@[expose] public noncomputable def ddhTagStep (g : G) (idxStar : ℕ) (Y : G)
    (tag : SaltedTRSTag Issue G n) (cs : List (SaltedTRSTag Issue G n × Option (ZMod q))) :
    PMF ((G × Option (ZMod q)) × List (SaltedTRSTag Issue G n × Option (ZMod q))) :=
  match cs.lookup tag with
  | some none => PMF.pure ((Y, none), cs)
  | some (some r) => PMF.pure ((r • g, some r), cs)
  | none =>
    if cs.length = idxStar then PMF.pure ((Y, none), (tag, none) :: cs)
    else (PMF.uniformOfFintype (ZMod q)).map fun r => ((r • g, some r), (tag, some r) :: cs)

/-- Stateful oracle handler answering adversary queries using `memoize` for `H_3` and `ddhTagStep`
for `H_1`. Never receives `x`, `y`, or `z`. -/
@[expose] public noncomputable def ddhOracleHandler (g : G) (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) (idxStar : ℕ) (Y : G) :
    SaltedTRSDomain Salt Issue M G n →
      StateT (List (SaltedTRSChalQuery Issue M G n × ZMod q) ×
        List (SaltedTRSTag Issue G n × Option (ZMod q))) PMF (SaltedTRSOut G q)
  | (a', .inl (.inl tag)) => fun (c3, cs) =>
    if a' = a then
      (ddhTagStep g idxStar Y tag cs).map fun (out, cs') => ((out.1, h1s tag), (c3, cs'))
    else PMF.pure (H₀ (a', .inl (.inl tag)), (c3, cs))
  | (a', .inr ch) => fun (c3, cs) =>
    if a' = a then
      (memoize (fun _ => PMF.uniformOfFintype (ZMod q)) ch c3).map fun (c, c3') =>
        ((f₁ ch, c), (c3', cs))
    else PMF.pure (H₀ (a', .inr ch), (c3, cs))
  | d => fun st => PMF.pure (H₀ d, st)

/-- Trapdoor-free post-challenge DDH loop (never receives `x`, `y`, `z`, or `Z`). -/
@[expose] public noncomputable def anonDDHPostLoop (g : G) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n)
    (idxStar : ℕ) (Y : G) (chal : Issue) :
    ℕ → Option (State × SaltedTRSSig G q n) →
      List (SaltedTRSChalQuery Issue M G n × ZMod q) ×
        List (SaltedTRSTag Issue G n × Option (ZMod q)) → PMF Bool
  | r, st, (c3, cs) =>
    (ProbOracleComp.runWith (ddhOracleHandler g a H₀ h1s f₁ idxStar Y)
      (B ⟨a, ring, st⟩) (c3, cs)).bind fun (act, (c3₁, cs₁)) =>
      match act with
      | .guess bit => PMF.pure bit
      | .challenge _ _ _ _ _ => PMF.pure false
      | .sign issue j m st' =>
        match r with
        | 0 => PMF.pure false
        | r' + 1 =>
          if issue = chal then PMF.pure false
          else
            (ddhTagStep g idxStar Y ⟨issue, ring⟩ cs₁).bind fun
              | ((_, none), _) => PMF.pure false
              | ((_, some rTag), cs₂) =>
                let a0 := trsMsgBase H₀ a ⟨issue, ring⟩ m
                let a1 := (trsPoint q j)⁻¹ • (rTag • ring j - a0)
                (simSigPMF g ⟨issue, ring⟩ m (rTag • g) a0 a1 c3₁).bind fun (sig, c3₂) =>
                  anonDDHPostLoop g a ring H₀ h1s f₁ B idxStar Y chal r' (some (st', sig))
                    (c3₂, cs₂)

/-- Trapdoor-free pre-challenge DDH loop receiving only `(ring, jStar, idxStar, Y, Z)` (never
`x`, `y`, or `z`). -/
@[expose] public noncomputable def anonDDHPreLoop (g : G) (side : Bool) (a : Salt)
    (ring : Fin n → G) (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n)
    (jStar : Fin n) (idxStar : ℕ) (Y Z : G) :
    ℕ → List Issue → Option (State × SaltedTRSSig G q n) →
      List (SaltedTRSChalQuery Issue M G n × ZMod q) ×
        List (SaltedTRSTag Issue G n × Option (ZMod q)) → PMF Bool
  | r, seen, st, (c3, cs) =>
    (ProbOracleComp.runWith (ddhOracleHandler g a H₀ h1s f₁ idxStar Y)
      (B ⟨a, ring, st⟩) (c3, cs)).bind fun (act, (c3₁, cs₁)) =>
      match act with
      | .guess _ => PMF.pure false
      | .challenge issue j₀ j₁ m st' =>
        if issue ∈ seen then PMF.pure false
        else if cond side j₁ j₀ = jStar then
          (ddhTagStep g idxStar Y ⟨issue, ring⟩ cs₁).bind fun
            | ((_, some _), _) => PMF.pure false
            | ((_, none), cs₂) =>
              let a0 := trsMsgBase H₀ a ⟨issue, ring⟩ m
              let a1 := (trsPoint q jStar)⁻¹ • (Z - a0)
              (simSigPMF g ⟨issue, ring⟩ m Y a0 a1 c3₁).bind fun (sig, c3₂) =>
                anonDDHPostLoop g a ring H₀ h1s f₁ B idxStar Y issue r (some (st', sig)) (c3₂, cs₂)
        else PMF.pure false
      | .sign issue j m st' =>
        match r with
        | 0 => PMF.pure false
        | r' + 1 =>
          (ddhTagStep g idxStar Y ⟨issue, ring⟩ cs₁).bind fun
            | ((_, none), _) => PMF.pure false
            | ((_, some rTag), cs₂) =>
              let a0 := trsMsgBase H₀ a ⟨issue, ring⟩ m
              let a1 := (trsPoint q j)⁻¹ • (rTag • ring j - a0)
              (simSigPMF g ⟨issue, ring⟩ m (rTag • g) a0 a1 c3₁).bind fun (sig, c3₂) =>
                anonDDHPreLoop g side a ring H₀ h1s f₁ B jStar idxStar Y Z r' (issue :: seen)
                  (some (st', sig)) (c3₂, cs₂)

/-- Per-sample DDH distinguisher PMF taking `(Y, Z)` with `pkStar = x * g` embedded at `jStar`. -/
@[expose] public noncomputable def anonDDHOfSalt [Fintype Salt] [Fintype Issue] [Fintype M]
    [Fintype G] [NeZero n] {P : ℕ} (g : G) (qSign T : ℕ) (real side : Bool)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (a : Salt) : PMF Bool :=
  (PMF.uniformOfFintype (Fin n)).bind fun jStar =>
    (PMF.uniformOfFintype (Fin (anonTagSlots qSign T))).bind fun idxStar =>
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (ZMod q)).bind fun y =>
          (PMF.uniformOfFintype (ZMod q)).bind fun z =>
            (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rRing =>
              O.toPMF.bind fun H₀ =>
                (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
                  (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
                    let ring : Fin n → G := Function.update (fun j => rRing j • g) jStar (x • g)
                    let Z : G := if real then (x * y) • g else z • g
                    anonDDHPreLoop g side a ring H₀ h1s f₁ B jStar idxStar.val (y • g) Z qSign
                      [] none ([], [])

end ReductionBodies

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
