/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Games
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ForkingReduction
public import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
public import CslibFrontier.Probability.IID
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.ExculpProof
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SqrtExpect
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Positivity

/-!
# Adaptive Exculpability of Salted Traceable Ring Signatures in `BF-ROM` and `AI-ROM`

This module proves concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` adaptive `qSign`-signing-query
exculpability (framing resistance) reduction steps for the salted Fujisaki-Suzuki traceable ring
signature:

* `saltedTrsExculpDLogGame`: transparently exposed (`@[expose]`) trapdoor-free single-key forking
  discrete-logarithm game receiving only `pkStar = skStar * g` (never `skStar`), programming
  `H_1(a, tag) = h1 tag * g`, answering honest signing queries via special-HVZK without `skStar`,
  selecting the fresh framed signature, forking `H_3`, and extracting `skStar`.
* `bfrom_saltedTrsExculp_le`: for cyclic prime-order `(G, g)` (`Bijective (w => w * g)`), `n < q`,
  with `Q = (qSign + 1) * T + 3 * qSign + 5` and `Qro = (qSign + 1) * T`,
  `Pr[bfromGame O (saltedTrsExculpExperiment q n g qSign) B] <=`
  `  P / |Salt| + (Q + Q * (n^2 + Q * n^3) + qSign * (qSign + Qro) + (Qro + 1)) / q +`
  `  sqrt ((Qro + 1) * Pr[saltedTrsExculpDLogGame q n g qSign T O B])`.
* `airom_saltedTrsExculp_le_of_dlog_le`, `airom_saltedTrsExculp_le_two_of_dlog_le`,
  `airom_saltedTrsExculp_zero_le_of_dlog_le`, `negligible_airom_saltedTrsExculp_of_dlog_le`:
  concrete `(S, T)`-`AI-ROM` reduction steps (`1 <= P`, `0 < slack`), junk-free `S = 0` pure-ROM
  corollary, and sharp `Filter.Eventually` `Negligible` lift at the single balanced budget
  `trsSearchBudget (S k) ((qSign k + 1) * T k + 3 * qSign k + 5) k`.

## Scope disclosure (intermediate reduction steps)

These conditional `AI-ROM` and asymptotic bounds are reduction steps, not standalone computational
discrete-logarithm security theorems: `AIROMAdversary` is computationally unbounded (query-bounded
only, without an adversary efficiency class or reduction efficiency certificate), and each
conditional theorem assumes a uniform bound directly on the proof-built `saltedTrsExculpDLogGame`.
Standalone computational DLog security for salted TRS in `AI-ROM` remains open (tracked in #25914).
Moreover, for general `T >= 1` online adversaries, a non-trivial `hDLog` bound requires `P < q`.
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped NNReal Probability

/-! ### Trapdoor-Free Forking DLog Game -/

section ExculpDLogGameDef

variable {Salt Issue M G State : Type} {q n : ℕ}
  [DecidableEq Salt] [DecidableEq Issue] [DecidableEq M]
  [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

/-- Two-channel oracle specification used inside `saltedTrsExculpDLogGame`: `.inl (tag, iStar, m)`
answers an honest signing request without `skStar`, and `.inr ch` answers an `H_3` challenge. -/
public abbrev SaltedTRSExculpTwoChan (Issue M G : Type) (q n : ℕ) :
    (SaltedTRSTag Issue G n × Fin n × M) ⊕ SaltedTRSChalQuery Issue M G n → Type :=
  (fun _ : SaltedTRSTag Issue G n × Fin n × M => SaltedTRSSig G q n) ⊕ₒ
    (fun _ : SaltedTRSChalQuery Issue M G n => ZMod q)

/-- `Fintype` instance on `SaltedTRSExculpTwoChan`. -/
public instance instFintypeSaltedTRSExculpTwoChan [Fintype G] :
    ∀ r : (SaltedTRSTag Issue G n × Fin n × M) ⊕ SaltedTRSChalQuery Issue M G n,
      Fintype (SaltedTRSExculpTwoChan Issue M G q n r)
  | .inl _ => instFintypeSaltedTRSSig
  | .inr _ => inferInstanceAs (Fintype (ZMod q))

/-- Overwrite the `H_1` slot at salt `a` with `(f1 tag, f1s tag)`, leaving all other entries of
`H₀` unchanged. -/
@[expose] public def saltedTrsExculpPlantTag (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSTag Issue G n → G) (f₁s : SaltedTRSTag Issue G n → ZMod q) :
    SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q
  | (a', .inl (.inl tag)) => if a' = a then (f₁ tag, f₁s tag) else H₀ (a', .inl (.inl tag))
  | d => H₀ d

/-- Route adversary RO queries on `(a, .inr ch)` to the challenge channel of
`SaltedTRSExculpTwoChan` and all other queries to `Hbase`. -/
@[expose] public def saltedTrsExculpDLogRoute (a : Salt)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) :
    SaltedTRSDomain Salt Issue M G n →
      ProbOracleComp (SaltedTRSExculpTwoChan Issue M G q n) (SaltedTRSOut G q)
  | (a', .inr ch) =>
    if a' = a then
      (fun c => (f₁ ch, c)) <$>
        ProbOracleComp.query (Sum.inr ch : (SaltedTRSTag Issue G n × Fin n × M) ⊕ _)
    else pure (Hbase (a', .inr ch))
  | d => pure (Hbase d)

/-- Trapdoor-free exculpability loop receiving only `pkStar = skStar * g` (never `skStar`). -/
@[expose] public def saltedTrsExculpDLogLoop (i₀ : Issue) (m₀ : M) (g : G) (a : Salt) (pkStar : G)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) :
    ℕ → List (SaltedTRSTag Issue G n × M) → Option (State × SaltedTRSSig G q n) →
      ProbOracleComp (SaltedTRSExculpTwoChan Issue M G q n)
        (Option (SaltedTRSTag Issue G n × Fin n × M) ×
          (SaltedTRSChalQuery Issue M G n × SaltedTRSSig G q n))
  | 0, log, st => do
    match ← ProbOracleComp.simulate (saltedTrsExculpDLogRoute a Hbase f₁)
        (B ⟨a, pkStar, st⟩) with
    | .sign _ _ _ _ =>
      pure (none, (⟨⟨i₀, fun _ => 0⟩, m₀, 0, fun _ => 0, fun _ => 0⟩, ⟨0, fun _ => 0, fun _ => 0⟩))
    | .frame tag iStar m₁ sig₁ m₂ sig₂ =>
      let (m, sig) := if (tag, m₁) ∉ log then (m₁, sig₁) else (m₂, sig₂)
      let ch : SaltedTRSChalQuery Issue M G n :=
        ⟨tag, m, sig.a1, trsCommitG g tag sig,
          trsCommitH (trsTagBase Hbase a tag) (trsMsgBase Hbase a tag m) sig⟩
      pure (some (tag, iStar, m), (ch, sig))
  | r + 1, log, st => do
    match ← ProbOracleComp.simulate (saltedTrsExculpDLogRoute a Hbase f₁)
        (B ⟨a, pkStar, st⟩) with
    | .frame tag iStar m₁ sig₁ m₂ sig₂ =>
      let (m, sig) := if (tag, m₁) ∉ log then (m₁, sig₁) else (m₂, sig₂)
      let ch : SaltedTRSChalQuery Issue M G n :=
        ⟨tag, m, sig.a1, trsCommitG g tag sig,
          trsCommitH (trsTagBase Hbase a tag) (trsMsgBase Hbase a tag m) sig⟩
      pure (some (tag, iStar, m), (ch, sig))
    | .sign tag iStar m st' =>
      if tag.ring iStar = pkStar then do
        let sig ← ProbOracleComp.query
          (Sum.inl (tag, iStar, m) : (SaltedTRSTag Issue G n × Fin n × M) ⊕ _)
        saltedTrsExculpDLogLoop i₀ m₀ g a pkStar Hbase f₁ B r ((tag, m) :: log) (some (st', sig))
      else
        pure (none,
          (⟨⟨i₀, fun _ => 0⟩, m₀, 0, fun _ => 0, fun _ => 0⟩, ⟨0, fun _ => 0, fun _ => 0⟩))

/-- Secret-key-free special-HVZK signer for `saltedTrsExculpDLogGame`. -/
@[expose] public def saltedTrsExculpDLogSigner (g : G) (h1 : SaltedTRSTag Issue G n → ZMod q)
    (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G) :
    ForkingReduction.Signer (SaltedTRSTag Issue G n × Fin n × M) (SaltedTRSSig G q n)
      (SaltedTRSChalQuery Issue M G n) (ZMod q) (SaltedTRSTag Issue G n × M)
      (SaltedTRSSimCoins q n) where
  fallback := ⟨0, 0⟩
  step sim req :=
    let (tag, iStar, m) := req
    let a1 := (trsPoint q iStar)⁻¹ • (h1 tag • tag.ring iStar - msgBase tag m)
    let sig : SaltedTRSSig G q n := ⟨a1, sim.chal, sim.resp⟩
    let ch : SaltedTRSChalQuery Issue M G n :=
      ⟨tag, m, a1, trsCommitG g tag sig, trsCommitH (tagBase tag) (msgBase tag m) sig⟩
    (sig, some (ch, ∑ i : Fin n, sim.chal i, (tag, m)))

/-- Final frame acceptance and freshness check for `saltedTrsExculpDLogGame`. -/
@[expose] public def saltedTrsExculpDLogCheck (g : G) (pkStar : G)
    (h1 : SaltedTRSTag Issue G n → ZMod q)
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
@[expose] public def saltedTrsExculpDLogExtract (sig₁ sig₂ : SaltedTRSSig G q n) :
    Option (ZMod q) :=
  ((List.finRange n).find? fun i => decide (sig₁.chal i ≠ sig₂.chal i)).map fun i =>
    (sig₁.resp i - sig₂.resp i) * (sig₂.chal i - sig₁.chal i)⁻¹

end ExculpDLogGameDef

/-- Transparently exposed (`@[expose]`), trapdoor-free single-key forking DLog game for adaptive
exculpability of salted TRS. Samples `a`, `skStar <- ZMod q`, `H₀ <- O.toPMF`, `h1, h1s`, and
`f₁`, passes only `pkStar = skStar * g` (never `skStar`) to `saltedTrsExculpDLogLoop`, simulates
up to `qSign` signing queries via special-HVZK, forks `H_3` on the fresh framed signature, and
accepts iff `saltedTrsExculpDLogExtract` recovers `some skStar`. Returns `PMF.pure false` when
`Issue` or `M` is empty. Carries no adversary or extractor efficiency certificate; bounding it
directly is a reduction step (#25914). -/
@[expose] public noncomputable def saltedTrsExculpDLogGame {Salt Issue M G State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Issue] [DecidableEq Issue]
    [Fintype M] [DecidableEq M] [AddCommGroup G] [Fintype G] [DecidableEq G] {P : ℕ}
    (q n : ℕ) [Module (ZMod q) G] [Fact q.Prime] (g : G) (qSign T : ℕ)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) : Game :=
  letI := Classical.propDecidable (Nonempty Issue ∧ Nonempty M)
  if hIM : Nonempty Issue ∧ Nonempty M then
    let i₀ := Classical.choice hIM.1
    let m₀ := Classical.choice hIM.2
    (PMF.uniformOfFintype Salt).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun skStar =>
        O.toPMF.bind fun H₀ =>
          (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
            (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
              (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
                let pkStar := skStar • g
                let Hbase := saltedTrsExculpPlantTag a H₀ (fun t => h1 t • g) h1s
                let prog := saltedTrsExculpDLogLoop i₀ m₀ g a pkStar Hbase f₁ B qSign [] none
                let σ := saltedTrsExculpDLogSigner g h1 (trsTagBase Hbase a) (trsMsgBase Hbase a)
                let κ := saltedTrsExculpDLogCheck g pkStar h1 (trsTagBase Hbase a)
                  (trsMsgBase Hbase a)
                let coins := (ProbOracleComp.coinLaw prog).bind fun ω =>
                  ((Probability.PMF.iid (PMF.uniformOfFintype (SaltedTRSSimCoins q n))
                    (qSign + (qSign + 1) * T)).map List.ofFn).map fun s => (ω, s)
                (Forking.fork coins (OracleComp.forkingAlgorithm (0 : ZMod q)
                  ((qSign + 1) * T + 1) fun p =>
                    ForkingReduction.program σ κ (ProbOracleComp.fixCoins prog p.1) p.2)).map fun
                      | none => false
                      | some (_, ((_, o₁), _), ((_, o₂), _)) =>
                        saltedTrsExculpDLogExtract o₁.response o₂.response == some skStar
  else PMF.pure false

section ExculpBounds

variable {Salt Issue M G State : Type} {q n : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Issue] [DecidableEq Issue] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

private def mapExculpChan {α : Type} :
    ProbOracleComp (SaltedTRSExculpTwoChan Issue M G q n) α →
    ProbOracleComp (TrsTwoChan Issue M G q n) α
  | .pure x => .pure x
  | .liftBind (.inl k) cont => .liftBind (.inl k) fun c => mapExculpChan (cont c)
  | .liftBind (.inr (.inl r)) cont =>
    .liftBind (.inr (.inl ⟨r.1, r.2.1, r.2.2⟩)) fun sig => mapExculpChan (cont sig)
  | .liftBind (.inr (.inr ch)) cont =>
    .liftBind (.inr (.inr ch)) fun c => mapExculpChan (cont c)

private def mapExculpOC {α : Type} :
    OracleComp (SaltedTRSExculpTwoChan Issue M G q n) α →
    OracleComp (TrsTwoChan Issue M G q n) α
  | .pure x => .pure x
  | .liftBind (.inl r) cont =>
    .liftBind (.inl ⟨r.1, r.2.1, r.2.2⟩) fun sig => mapExculpOC (cont sig)
  | .liftBind (.inr ch) cont =>
    .liftBind (.inr ch) fun c => mapExculpOC (cont c)

private def mapExculpCoins {α : Type} :
    ∀ p : ProbOracleComp (SaltedTRSExculpTwoChan Issue M G q n) α,
      ProbOracleComp.Coins p ≃ ProbOracleComp.Coins (mapExculpChan p)
  | .pure _ => Equiv.refl PUnit
  | .liftBind (.inl _) cont => Equiv.sigmaCongrRight fun c => mapExculpCoins (cont c)
  | .liftBind (.inr (.inl _)) cont => Equiv.piCongrRight fun sig => mapExculpCoins (cont sig)
  | .liftBind (.inr (.inr _)) cont => Equiv.piCongrRight fun c => mapExculpCoins (cont c)

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Issue] [DecidableEq Issue] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] in
private theorem mapExculpChan_coinLaw {α : Type}
    (p : ProbOracleComp (SaltedTRSExculpTwoChan Issue M G q n) α) :
    (ProbOracleComp.coinLaw p).map (mapExculpCoins p) =
      ProbOracleComp.coinLaw (mapExculpChan p) := by
  induction p with
  | pure a =>
    exact (congrArg (PMF.map _) (ProbOracleComp.coinLaw_pure a)).trans
      ((PMF.pure_map _ _).trans (ProbOracleComp.coinLaw_pure a).symm)
  | liftBind r cont ih =>
    rcases r with k | (req | ch)
    · change PMF.map (fun x : (c : Fin (k + 1)) × ProbOracleComp.Coins (cont c) =>
          (⟨x.1, mapExculpCoins (cont x.1) x.2⟩ :
            (c : Fin (k + 1)) × ProbOracleComp.Coins (mapExculpChan (cont c))))
          (ProbOracleComp.coinLaw (.liftBind (.inl k) cont)) =
        ProbOracleComp.coinLaw (.liftBind (.inl k) fun c => mapExculpChan (cont c))
      rw [ProbOracleComp.coinLaw_liftBind_inl, ProbOracleComp.coinLaw_liftBind_inl,
        ← PMF.bind_pure_comp, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun c => ?_)
      rw [PMF.bind_map, ← ih c, PMF.map_comp]
      exact PMF.bind_pure_comp _ _
    · simp only [mapExculpChan, mapExculpCoins, ProbOracleComp.coinLaw_liftBind_inr]
      exact (Probability.PMF.pi_map (fun y => ProbOracleComp.coinLaw (cont y))
        (fun y => mapExculpCoins (cont y))).symm.trans (congrArg Probability.PMF.pi (funext ih))
    · simp only [mapExculpChan, mapExculpCoins, ProbOracleComp.coinLaw_liftBind_inr]
      exact (Probability.PMF.pi_map (fun y => ProbOracleComp.coinLaw (cont y))
        (fun y => mapExculpCoins (cont y))).symm.trans (congrArg Probability.PMF.pi (funext ih))

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Issue] [DecidableEq Issue] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime] in
private theorem fixCoins_mapExculpChan {α : Type}
    (p : ProbOracleComp (SaltedTRSExculpTwoChan Issue M G q n) α) (ω : ProbOracleComp.Coins p) :
    ProbOracleComp.fixCoins (mapExculpChan p) (mapExculpCoins p ω) =
      mapExculpOC (ProbOracleComp.fixCoins p ω) := by
  induction p with
  | pure _ => rfl
  | liftBind r cont ih =>
    rcases r with k | (req | ch)
    · exact ih ω.1 ω.2
    · exact congrArg _ (funext fun sig => ih sig (ω sig))
    · exact congrArg _ (funext fun c => ih c (ω c))

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Issue] [Fintype M] [Fintype G] in
private theorem program_mapExculpOC {CandM CandT CandZ : Type} (g : G)
    (h1 : SaltedTRSTag Issue G n → ZMod q)
    (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G)
    (κ : ForkingReduction.Check CandM CandT (ZMod q) CandZ
      (SaltedTRSChalQuery Issue M G n) (SaltedTRSTag Issue G n × M))
    (oc : OracleComp (SaltedTRSExculpTwoChan Issue M G q n) (CandM × (CandT × CandZ)))
    (samples : List (SaltedTRSSimCoins q n)) :
    ForkingReduction.program
      (trsForkSigner g tagBase msgBase (trsSimSlope h1 msgBase) fun req => (req.tag, req.msg)) κ
      (mapExculpOC oc) samples =
      ForkingReduction.program (saltedTrsExculpDLogSigner g h1 tagBase msgBase) κ oc samples := by
  have hstep {α : Type} (x : OracleComp (SaltedTRSExculpTwoChan Issue M G q n) α)
      (s : ForkingReduction.State (SaltedTRSChalQuery Issue M G n) (ZMod q)
        (SaltedTRSTag Issue G n × M) (SaltedTRSSimCoins q n)) :
      (OracleComp.interpret (ForkingReduction.handler
        (trsForkSigner g tagBase msgBase (trsSimSlope h1 msgBase) fun req => (req.tag, req.msg)))
        (mapExculpOC x)).run s =
      (OracleComp.interpret (ForkingReduction.handler
        (saltedTrsExculpDLogSigner g h1 tagBase msgBase)) x).run s := by
    induction x generalizing s with
    | pure _ => rfl
    | liftBind r cont ih =>
      cases r with
      | inl req =>
        change (ForkingReduction.handler (trsForkSigner g tagBase msgBase (trsSimSlope h1 msgBase)
          fun req => (req.tag, req.msg)) (.inl ⟨req.1, req.2.1, req.2.2⟩) >>= fun sig =>
          OracleComp.interpret _ (mapExculpOC (cont sig))).run s =
          (ForkingReduction.handler (saltedTrsExculpDLogSigner g h1 tagBase msgBase) (.inl req) >>=
          fun sig => OracleComp.interpret _ (cont sig)).run s
        simp only [StateT.run_bind, ForkingReduction.handler, trsForkSigner,
          saltedTrsExculpDLogSigner, trsSimSlope]
        exact ih _ _
      | inr ch =>
        change (ForkingReduction.handler (trsForkSigner g tagBase msgBase (trsSimSlope h1 msgBase)
          fun req => (req.tag, req.msg)) (.inr ch) >>= fun c =>
          OracleComp.interpret _ (mapExculpOC (cont c))).run s =
          (ForkingReduction.handler (saltedTrsExculpDLogSigner g h1 tagBase msgBase) (.inr ch) >>=
          fun c => OracleComp.interpret _ (cont c)).run s
        simp only [StateT.run_bind, ForkingReduction.handler]
        cases hlu : s.table.lookup ch with
        | some entry =>
          dsimp only [StateT.run]
          rw [hlu]
          simp only [pure_bind]
          exact ih entry.1 _
        | none =>
          simp only [map_eq_pure_bind]
          exact congrArg _ (funext fun ⟨c, s'⟩ => ih c s')
  simp only [ForkingReduction.program, hstep]

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Issue] [DecidableEq Issue] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime] in
private theorem mapExculpChan_bind {α β : Type}
    (x : ProbOracleComp (SaltedTRSExculpTwoChan Issue M G q n) α)
    (k : α → ProbOracleComp (SaltedTRSExculpTwoChan Issue M G q n) β) :
    mapExculpChan (x >>= k) = mapExculpChan x >>= fun v => mapExculpChan (k v) := by
  induction x with
  | pure _ => rfl
  | liftBind r cont ih =>
    rcases r with m | (req | ch) <;> exact congrArg _ (funext ih)

omit [Fintype Salt] [Nonempty Salt] [Fintype Issue] [DecidableEq Issue]
  [Fintype M] [DecidableEq M] [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Module (ZMod q) G] [Fact q.Prime] in
private theorem mapExculpChan_simulate_route {α : Type} (a : Salt)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) (p : SaltedTRSComp Salt Issue M G q n α) :
    mapExculpChan (ProbOracleComp.simulate (saltedTrsExculpDLogRoute a Hbase f₁) p) =
      ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) p := by
  induction p using OracleComp.induction with
  | pure _ => rfl
  | query_bind r cont ih =>
    cases r with
    | inl m =>
      change mapExculpChan (ProbOracleComp.sample (ProbComp.unifFin m) >>=
        fun i => ProbOracleComp.simulate (saltedTrsExculpDLogRoute a Hbase f₁) (cont i)) =
        ProbOracleComp.sample (ProbComp.unifFin m) >>=
        fun i => ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) (cont i)
      rw [mapExculpChan_bind]
      exact congrArg _ (funext ih)
    | inr d =>
      change mapExculpChan (saltedTrsExculpDLogRoute a Hbase f₁ d >>=
        fun y => ProbOracleComp.simulate (saltedTrsExculpDLogRoute a Hbase f₁) (cont y)) =
        routeToTwoChan a Hbase f₁ d >>=
        fun y => ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) (cont y)
      rw [mapExculpChan_bind]
      refine (congrArg (· >>= _) ?_).trans (congrArg _ (funext ih))
      rcases d with ⟨a', _ | ch⟩
      · rfl
      · by_cases ha : a' = a
        · simp only [saltedTrsExculpDLogRoute, routeToTwoChan, ha, ↓reduceIte, map_eq_pure_bind]
          rw [mapExculpChan_bind]
          rfl
        · simp only [saltedTrsExculpDLogRoute, routeToTwoChan, ha, ↓reduceIte]
          rfl

omit [Fintype Salt] [Nonempty Salt] [Fintype Issue] [Fintype M] [Fintype G] in
private theorem mapExculpChan_exculpLoop (i₀ : Issue) (m₀ : M) (g : G) (a : Salt) (pkStar : G)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) :
    ∀ r log st,
      mapExculpChan (saltedTrsExculpDLogLoop i₀ m₀ g a pkStar Hbase f₁ B r log st) =
        exculpTwoChanLoop i₀ m₀ g a pkStar Hbase f₁ B r log st
  | 0, _, _ => by
    rw [saltedTrsExculpDLogLoop, exculpTwoChanLoop, mapExculpChan_bind,
      mapExculpChan_simulate_route]
    exact congrArg _ (funext fun act => by cases act <;> rfl)
  | r' + 1, _, _ => by
    rw [saltedTrsExculpDLogLoop, exculpTwoChanLoop, mapExculpChan_bind,
      mapExculpChan_simulate_route]
    refine congrArg _ (funext fun act => ?_)
    cases act with
    | frame => rfl
    | sign tag iStar m st' =>
      dsimp only
      split_ifs
      · exact congrArg _ (funext fun _ =>
          mapExculpChan_exculpLoop i₀ m₀ g a pkStar Hbase f₁ B r' _ _)
      · rfl

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Issue] [Fintype M] in
private theorem fork_mapExculpChan {CandM CandT CandZ : Type} (g : G)
    (h1 : SaltedTRSTag Issue G n → ZMod q)
    (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G)
    (κ : ForkingReduction.Check CandM CandT (ZMod q) CandZ
      (SaltedTRSChalQuery Issue M G n) (SaltedTRSTag Issue G n × M))
    (p₁ : ProbOracleComp (SaltedTRSExculpTwoChan Issue M G q n) (CandM × (CandT × CandZ)))
    (p₂ : ProbOracleComp (TrsTwoChan Issue M G q n) (CandM × (CandT × CandZ)))
    (hp : mapExculpChan p₁ = p₂) (qS qH : ℕ) :
    let σ₁ := saltedTrsExculpDLogSigner g h1 tagBase msgBase
    let coins₁ := (ProbOracleComp.coinLaw p₁).bind fun ω =>
      ((Probability.PMF.iid (PMF.uniformOfFintype (SaltedTRSSimCoins q n)) (qS + qH)).map
        List.ofFn).map fun s => (ω, s)
    Forking.fork coins₁ (OracleComp.forkingAlgorithm (0 : ZMod q) (qH + 1)
      fun p => ForkingReduction.program σ₁ κ (ProbOracleComp.fixCoins p₁ p.1) p.2) =
      trsForkPMF g tagBase msgBase (trsSimSlope h1 msgBase) (fun req => (req.tag, req.msg))
        κ p₂ qS qH := by
  subst hp
  rw [trsForkPMF, trsForkCoins, ← mapExculpChan_coinLaw p₁]
  simp only [Forking.fork, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, Forking.onTapes, OracleComp.forkingAlgorithm,
    fixCoins_mapExculpChan, program_mapExculpOC]
  rfl

private theorem saltedTrsExculpDLogGame_eq_bind {P : ℕ} (hIM : Nonempty Issue ∧ Nonempty M)
    (g : G) (qSign T : ℕ)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) :
    saltedTrsExculpDLogGame q n g qSign T O B =
      (PMF.uniformOfFintype Salt).bind
        (exculpDLogOfSalt (Classical.choice hIM.1) (Classical.choice hIM.2) g qSign T O B) := by
  have hdef : saltedTrsExculpDLogGame q n g qSign T O B =
      (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun skStar =>
          O.toPMF.bind fun H₀ =>
            (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
              (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
                (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
                  let i₀ := Classical.choice hIM.1
                  let m₀ := Classical.choice hIM.2
                  let pkStar := skStar • g
                  let Hbase := saltedTrsExculpPlantTag a H₀ (fun t => h1 t • g) h1s
                  let prog := saltedTrsExculpDLogLoop i₀ m₀ g a pkStar Hbase f₁ B qSign [] none
                  let σ := saltedTrsExculpDLogSigner g h1 (trsTagBase Hbase a) (trsMsgBase Hbase a)
                  let κ := saltedTrsExculpDLogCheck g pkStar h1 (trsTagBase Hbase a)
                    (trsMsgBase Hbase a)
                  let coins := (ProbOracleComp.coinLaw prog).bind fun ω =>
                    ((Probability.PMF.iid (PMF.uniformOfFintype (SaltedTRSSimCoins q n))
                      (qSign + (qSign + 1) * T)).map List.ofFn).map fun s => (ω, s)
                  (Forking.fork coins (OracleComp.forkingAlgorithm (0 : ZMod q)
                    ((qSign + 1) * T + 1) fun p =>
                      ForkingReduction.program σ κ (ProbOracleComp.fixCoins prog p.1) p.2)).map fun
                        | none => false
                        | some (_, ((_, o₁), _), ((_, o₂), _)) =>
                          saltedTrsExculpDLogExtract o₁.response o₂.response == some skStar := by
    rw [saltedTrsExculpDLogGame]
    exact dite_eq_left hIM
  rw [hdef]
  change (PMF.uniformOfFintype Salt).bind _ = (PMF.uniformOfFintype Salt).bind _
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun skStar =>
    congrArg (PMF.bind _) (funext fun H₀ => congrArg (PMF.bind _) (funext fun h1 =>
      congrArg (PMF.bind _) (funext fun h1s => congrArg (PMF.bind _) (funext fun f₁ => ?_))))))
  have hpt : saltedTrsExculpPlantTag a H₀ (fun t => h1 t • g) h1s =
      plantTag a H₀ (fun t => h1 t • g) h1s := funext fun d => by
    rcases d with ⟨_, (_ | _) | _⟩ <;> rfl
  rw [hpt]
  exact congrArg (PMF.map _) (fork_mapExculpChan g h1 _ _ _ _ _
    (mapExculpChan_exculpLoop _ _ g a (skStar • g) _ f₁ B qSign [] none) qSign ((qSign + 1) * T))

omit [Nonempty Salt] in
private theorem exculp_resample_tag_chal {P : ℕ}
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    {a : Salt} (ha : ∀ d ∈ O.fixed, d.1 ≠ a) (g : G)
    (body : (SaltedTRSTag Issue G n → ZMod q) →
      (SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) → PMF Bool) :
    (O.toPMF.bind fun H₀ =>
      (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
          body h1 (plantTag a H₀ (fun t => h1 t • g) h1s)) =
      O.toPMF.bind fun H₀ =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
          (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
            (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
              (uniformOracle (SaltedTRSChalQuery Issue M G n) (ZMod q)).bind fun f₂ =>
                body h1 (plantChal a (plantTag a H₀ (fun t => h1 t • g) h1s) f₁ f₂) := by
  rw [bind_resample_chal O ha]
  refine congrArg (O.toPMF.bind ·) (funext fun H₀ => ?_)
  have hcm (f₁ : SaltedTRSChalQuery Issue M G n → G)
      (f₂ : SaltedTRSChalQuery Issue M G n → ZMod q) (h1 h1s : SaltedTRSTag Issue G n → ZMod q) :
      plantTag a (plantChal a H₀ f₁ f₂) (fun t => h1 t • g) h1s =
        plantChal a (plantTag a H₀ (fun t => h1 t • g) h1s) f₁ f₂ := by
    funext d
    rcases d with ⟨a', (_ | _) | _⟩ <;> simp [plantTag, plantChal]
  simp_rw [hcm]
  exact bind_comm_2x2 _ _ _ _ _

omit [Nonempty Salt] in
private theorem exculp_split_real {P qSign : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) {a : Salt}
    (ha : ∀ d ∈ O.fixed, d.1 ≠ a) (skStar : ZMod q) :
    Pr[O.toPMF.bind fun H =>
        ProbComp.eval ((saltedTrsExculpLoop g a skStar B qSign [] none).run fun d => pure (H d))] ≤
      Pr[O.toPMF.bind fun H₀ =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
          (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
            ProbComp.eval ((exculpLoopWith g a skStar B (exculpCheckUnbound g a) qSign [] none).run
              fun d => pure (plantTag a H₀ (fun t => h1 t • g) h1s d))] +
      Pr[O.toPMF.bind fun H₀ =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
          (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
            ProbComp.eval ((exculpLoopWith g a skStar B (exculpCheckH2Bad a h1) qSign [] none).run
              fun d => pure (plantTag a H₀ (fun t => h1 t • g) h1s d))] +
      Pr[O.toPMF.bind fun H₀ =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
          (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
            ProbComp.eval ((exculpLoopWith g a skStar B (exculpCheckGood g a (skStar • g) h1)
              qSign [] none).run fun d => pure (plantTag a H₀ (fun t => h1 t • g) h1s d))] := by
  rw [bind_resample_tag O ha, show (O.toPMF.bind fun H₀ => _) = (O.toPMF.bind fun H₀ =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
          (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
            ProbComp.eval ((saltedTrsExculpLoop g a skStar B qSign [] none).run
              fun d => pure (plantTag a H₀ (fun t => h1 t • g) h1s d))) from
      congrArg _ (funext fun _ => uniformOracle_map_comp_equiv (Equiv.ofBijective _ hg) _)]
  exact bind_apply_toReal_le_three _ _ _ _ _ fun _ =>
    bind_apply_toReal_le_three _ _ _ _ _ fun _ =>
      bind_apply_toReal_le_three _ _ _ _ _ fun _ =>
        exculp_eval_le_three hnq g a skStar _ B qSign _ fun _ => by simp [trsTagBase, plantTag]

omit [Nonempty Salt] in
private theorem exculp_h2Bad_avg_le {P qSign T : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    {B : SaltedTRSExculpOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T)
    {a : Salt} (ha : ∀ d ∈ O.fixed, d.1 ≠ a) (skStar : ZMod q) :
    let Q := (qSign + 1) * T + 3 * qSign + 5
    Pr[O.toPMF.bind fun H₀ =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
          (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
            ProbComp.eval ((exculpLoopWith g a skStar B (exculpCheckH2Bad a h1) qSign [] none).run
              fun d => pure (plantTag a H₀ (fun t => h1 t • g) h1s d))] ≤
      ((Q * (n * n + Q * (n * n * n)) : ℕ) : ℝ) / (q : ℝ) := by
  rw [bind_resample_msg O ha]
  have hcomm (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
      (h2 : SaltedTRSTag Issue G n × M → G) (h2s : SaltedTRSTag Issue G n × M → ZMod q)
      (h1 h1s : SaltedTRSTag Issue G n → ZMod q) :
      plantTag a (plantMsg a H₀ h2 h2s) (fun t => h1 t • g) h1s =
        plantMsg a (plantTag a H₀ (fun t => h1 t • g) h1s) h2 h2s :=
    funext fun d => by rcases d with ⟨_, (_ | _) | _⟩ <;> simp [plantTag, plantMsg]
  simp_rw [hcomm]
  rw [Probability.PMF.bind_apply_toReal]
  refine Probability.PMF.sum_mul_le _ _ _ fun _ => ?_
  rw [bind_comm_2x2, Probability.PMF.bind_apply_toReal]
  refine Probability.PMF.sum_mul_le _ _ _ fun _ => ?_
  rw [Probability.PMF.bind_apply_toReal]
  refine Probability.PMF.sum_mul_le _ _ _ fun _ => ?_
  rw [PMF.bind_comm, Probability.PMF.bind_apply_toReal]
  exact Probability.PMF.sum_mul_le _ _ _ fun _ => exculp_h2Bad_le hnq hg a skStar _ _ _ hB qSign

omit [Nonempty Salt] in
private theorem exculp_fresh_salt_le {P qSign T : ℕ} (i₀ : Issue) (m₀ : M) (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) (hB : ∀ c, (B c).IsQueryBounded T)
    {a : Salt} (ha : ∀ d ∈ O.fixed, d.1 ≠ a) :
    let Q := (qSign + 1) * T + 3 * qSign + 5
    let Qro := (qSign + 1) * T
    Pr[evalAgainstOracle O.toPMF (saltedTrsExculpBody g qSign B a)] ≤
      ((Q + Q * (n * n + Q * (n * n * n)) + qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) /
        (q : ℝ) +
        Real.sqrt (((Qro + 1 : ℕ) : ℝ) * Pr[exculpDLogOfSalt i₀ m₀ g qSign T O B a]) := by
  intro Q Qro
  simp only [evalAgainstOracle, saltedTrsExculpBody, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform, exculpDLogOfSalt]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ _ _ (by positivity) fun skStar _ => ?_
  rw [add_assoc (Q + _), Nat.cast_add, Nat.cast_add, add_div, add_div, add_assoc]
  refine (exculp_split_real (qSign := qSign) hnq hg O B ha skStar).trans
    (add_le_add (add_le_add ?_ (exculp_h2Bad_avg_le (qSign := qSign) hnq hg O hB ha skStar)) ?_)
  · rw [exculp_resample_tag_chal O ha g fun _ H =>
      ProbComp.eval ((exculpLoopWith g a skStar B (exculpCheckUnbound g a) qSign [] none).run
        fun d => pure (H d))]
    simp_rw [Probability.PMF.bind_apply_toReal]
    exact Probability.PMF.sum_mul_le _ _ _ fun _ => Probability.PMF.sum_mul_le _ _ _ fun _ =>
      Probability.PMF.sum_mul_le _ _ _ fun _ => Probability.PMF.sum_mul_le _ _ _ fun _ => by
        rw [← Probability.PMF.bind_apply_toReal]
        exact exculp_unbound_le g a skStar _ _ hB qSign
  · rw [exculp_resample_tag_chal O ha g fun h1 H =>
      ProbComp.eval ((exculpLoopWith g a skStar B (exculpCheckGood g a (skStar • g) h1)
        qSign [] none).run fun d => pure (H d))]
    exact Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ _ _ (by positivity) fun _ _ =>
      Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ _ _ (by positivity) fun _ _ =>
        Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ _ _ (by positivity) fun _ _ =>
          Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ _ _ (by positivity) fun _ _ =>
            exculp_good_pointwise_le i₀ m₀ hnq hg qSign T B hB a skStar _ _ _ _

/-- **Concrete `(P, T)`-`BF-ROM` adaptive exculpability reduction step.** For cyclic prime-order
`(G, g)` (`Bijective (w => w * g)`), `n < q`, any `T`-query online adversary making at most `qSign`
adaptive signing queries frames the target key with probability at most
`P / |Salt| + (Q + Q * (n^2 + Q * n^3) + qSign * (qSign + Qro) + (Qro + 1)) / q +`
`sqrt ((Qro + 1) * Pr[DLog])`, where `Q = (qSign + 1) * T + 3 * qSign + 5` and
`Qro = (qSign + 1) * T`. -/
public theorem bfrom_saltedTrsExculp_le {P qSign T : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) (hB : ∀ c, (B c).IsQueryBounded T) :
    let Q := (qSign + 1) * T + 3 * qSign + 5
    let Qro := (qSign + 1) * T
    (Game.succProbability (bfromGame O (saltedTrsExculpExperiment q n g qSign) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        ((Q + Q * (n * n + Q * (n * n * n)) + qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) /
          (q : ℝ) +
        Real.sqrt (((Qro + 1 : ℕ) : ℝ) *
          (Game.succProbability (saltedTrsExculpDLogGame q n g qSign T O B) : ℝ)) := by
  intro Q Qro
  by_cases hIM : Nonempty Issue ∧ Nonempty M
  · rw [Game.coe_succProbability, Game.coe_succProbability, bfromGame, saltedTrsExculpExperiment,
      saltedTrsExculpDLogGame_eq_bind hIM g qSign T O B]
    exact bfrom_trs_search_sqrt_le O _
      (exculpDLogOfSalt (Classical.choice hIM.1) (Classical.choice hIM.2) g qSign T O B)
      (by positivity) (by positivity) fun a ha =>
        exculp_fresh_salt_le (Classical.choice hIM.1) (Classical.choice hIM.2) hnq hg O B hB ha
  · exact eval_succProb_le_of_pure_false O _ (fun a skStar =>
      saltedTrsExculpLoop g a skStar B qSign [] none) rfl (by positivity) fun _ _ _ => by
        cases qSign <;> (
          simp only [saltedTrsExculpLoop, run_bind, ProbComp.eval_bind]
          exact (congrArg _ (funext fun
            | SaltedTRSExculpAction.sign t _ m _
            | SaltedTRSExculpAction.frame t _ m _ _ _ => False.elim (hIM ⟨⟨t.issue⟩, ⟨m⟩⟩))).trans
            (PMF.bind_const _ _))

/-- **Concrete `(S, T)`-`AI-ROM` adaptive exculpability reduction step** (multiplicative search
form, `1 <= P`, `0 < slack`). Intermediate reduction step (#25914). -/
public theorem airom_saltedTrsExculp_le_of_dlog_le {S T P qSign : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (A : SaltedTRSExculpAdversary Salt Issue M G State q n S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) {epsDLog : ℝ}
    (hDLog : ∀ (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
      (σ : BitString S),
      (Game.succProbability (saltedTrsExculpDLogGame q n g qSign T O (A.online σ)) : ℝ) ≤
        epsDLog) :
    let Q := (qSign + 1) * T + 3 * qSign + 5
    let Qro := (qSign + 1) * T
    (Game.succProbability (saltedTrsExculpGame q n g qSign A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (Q : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            ((Q + Q * (n * n + Q * (n * n * n)) + qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) /
              (q : ℝ) +
            Real.sqrt (((Qro + 1 : ℕ) : ℝ) * epsDLog)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedTrsExculpExperiment q n g qSign)
    (fun _ hB => isQueryBounded_saltedTrsExculpExperiment g hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedTrsExculp_le hnq hg O (A.online σ) (hA.online_bounded σ)).trans
        (add_le_add le_rfl (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left (hDLog O σ) (by positivity))))

/-- **Concrete `(S, T)`-`AI-ROM` adaptive exculpability reduction step** (factor-2 specialization
when `(S + slack) * Q <= P`). Intermediate reduction step (#25914). -/
public theorem airom_saltedTrsExculp_le_two_of_dlog_le {S T P qSign : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (A : SaltedTRSExculpAdversary Salt Issue M G State q n S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((qSign + 1) * T + 3 * qSign + 5 : ℕ) : ℝ) ≤ (P : ℝ))
    {epsDLog : ℝ}
    (hDLog : ∀ (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
      (σ : BitString S),
      (Game.succProbability (saltedTrsExculpDLogGame q n g qSign T O (A.online σ)) : ℝ) ≤
        epsDLog) :
    let Q := (qSign + 1) * T + 3 * qSign + 5
    let Qro := (qSign + 1) * T
    (Game.succProbability (saltedTrsExculpGame q n g qSign A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
          ((Q + Q * (n * n + Q * (n * n * n)) + qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) /
            (q : ℝ) +
          Real.sqrt (((Qro + 1 : ℕ) : ℝ) * epsDLog)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (saltedTrsExculpExperiment q n g qSign)
    (fun _ hB => isQueryBounded_saltedTrsExculpExperiment g hB) A hA hslack hregime fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedTrsExculp_le hnq hg O (A.online σ) (hA.online_bounded σ)).trans
        (add_le_add le_rfl (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left (hDLog O σ) (by positivity))))

/-- **Pure-ROM (`S = 0`) adaptive exculpability reduction step.** Junk-free bound without `P` or
`slack`. Intermediate reduction step (#25914). -/
public theorem airom_saltedTrsExculp_zero_le_of_dlog_le {T qSign : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (A : SaltedTRSExculpAdversary Salt Issue M G State q n 0) (hA : A.IsQueryBounded T)
    {epsDLog : ℝ}
    (hDLog : ∀ O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) 0,
      (Game.succProbability (saltedTrsExculpDLogGame q n g qSign T O (A.online Fin.elim0)) : ℝ) ≤
        epsDLog) :
    let Q := (qSign + 1) * T + 3 * qSign + 5
    let Qro := (qSign + 1) * T
    (Game.succProbability (saltedTrsExculpGame q n g qSign A) : ℝ) ≤
      ((Q + Q * (n * n + Q * (n * n * n)) + qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) /
        (q : ℝ) +
        Real.sqrt (((Qro + 1 : ℕ) : ℝ) * epsDLog) := by
  rw [saltedTrsExculpGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => (0, 0)) Fin.elim0]
  have h0 := bfrom_saltedTrsExculp_le (P := 0) (qSign := qSign) hnq hg
    ⟨∅, le_rfl, fun _ => (0, 0)⟩ (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  simp only [Nat.cast_zero, zero_div, zero_add] at h0
  exact h0.trans (add_le_add le_rfl (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (hDLog ⟨∅, le_rfl, fun _ => (0, 0)⟩) (by positivity))))

private theorem exculp_zero_advice_lift {s T P qSign : ℕ} (hs : s = 0) (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (A : SaltedTRSExculpAdversary Salt Issue M G State q n s) (hA : A.IsQueryBounded T)
    {b : ℝ≥0}
    (hd : ∀ (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
      (σ : BitString s),
      Game.succProbability (saltedTrsExculpDLogGame q n g qSign T O (A.online σ)) ≤ b) :
    let Q := (qSign + 1) * T + 3 * qSign + 5
    let Qro := (qSign + 1) * T
    (Game.succProbability (saltedTrsExculpGame q n g qSign A) : ℝ) ≤
      ((Q + Q * (n * n + Q * (n * n * n)) + qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) /
        (q : ℝ) +
        Real.sqrt (((Qro + 1 : ℕ) : ℝ) * (b : ℝ)) := by
  subst hs
  exact airom_saltedTrsExculp_zero_le_of_dlog_le hnq hg A hA
    (succProb_zero_of_widen (fun _ => (0, 0))
      (fun O => saltedTrsExculpDLogGame q n g qSign T O (A.online Fin.elim0))
      (fun O₁ O₂ hp => by
        by_cases hIM : Nonempty Issue ∧ Nonempty M
        · rw [saltedTrsExculpDLogGame_eq_bind hIM, saltedTrsExculpDLogGame_eq_bind hIM]
          exact congrArg (PMF.bind _) (funext fun _ => by simp only [exculpDLogOfSalt, hp])
        · simp [saltedTrsExculpDLogGame, hIM])
      fun O => hd O Fin.elim0)

end ExculpBounds

/-- **Asymptotic `AI-ROM` adaptive exculpability reduction step** at the single balanced budget
`P* k = trsSearchBudget (S k) ((qSign k + 1) * T k + 3 * qSign k + 5) k`. Intermediate reduction
step, not a standalone computational DLog theorem (#25914). -/
public theorem negligible_airom_saltedTrsExculp_of_dlog_le
    {Salt Issue M G State : ℕ → Type} {q n S T qSign : ℕ → ℕ}
    [∀ k, Fintype (Salt k)] [∀ k, Nonempty (Salt k)] [∀ k, DecidableEq (Salt k)]
    [∀ k, Fintype (Issue k)] [∀ k, DecidableEq (Issue k)]
    [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    [∀ k, AddCommGroup (G k)] [∀ k, Fintype (G k)] [∀ k, DecidableEq (G k)]
    [∀ k, Module (ZMod (q k)) (G k)] [∀ k, Fact (q k).Prime]
    (g : ∀ k, G k) (hnq : ∀ᶠ k in Filter.atTop, n k < q k)
    (hg : ∀ᶠ k in Filter.atTop, Function.Bijective fun w : ZMod (q k) => w • g k)
    (hn : PolynomiallyBounded n) (hqSign : PolynomiallyBounded qSign) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun k => (S k : ℝ≥0) / (Fintype.card (Salt k) : ℝ≥0))
    (hq : Negligible fun k => (1 : ℝ≥0) / (q k : ℝ≥0))
    (A : ∀ k, SaltedTRSExculpAdversary (Salt k) (Issue k) (M k) (G k) (State k) (q k) (n k) (S k))
    (hA : ∀ᶠ k in Filter.atTop, (A k).IsQueryBounded (T k))
    {dlogBound : ℕ → ℝ≥0} (hdlogNeg : Negligible dlogBound)
    (hDLog : ∀ᶠ k in Filter.atTop,
      let P := trsSearchBudget (S k) ((qSign k + 1) * T k + 3 * qSign k + 5) k
      ∀ (O : BitFixingOracle (SaltedTRSDomain (Salt k) (Issue k) (M k) (G k) (n k))
          (SaltedTRSOut (G k) (q k)) P) (σ : BitString (S k)),
        Game.succProbability (saltedTrsExculpDLogGame (q k) (n k) (g k) (qSign k) (T k) O
          ((A k).online σ)) ≤ dlogBound k) :
    Negligible fun k =>
      Game.succProbability (saltedTrsExculpGame (q k) (n k) (g k) (qSign k) (A k)) := by
  let Q : ℕ → ℕ := fun k => (qSign k + 1) * T k + 3 * qSign k + 5
  let Qro : ℕ → ℕ := fun k => (qSign k + 1) * T k
  let polyQ : ℕ → ℕ := fun k =>
    Q k + Q k * (n k * n k + Q k * (n k * n k * n k)) + qSign k * (qSign k + Qro k) + (Qro k + 1)
  refine negligible_trs_search_sqrt (q := q) (S := S) (T_exp := Q) (Qro := Qro) (polyQ := polyQ)
    (saltCard := fun k => Fintype.card (Salt k)) (by fun_prop) (by fun_prop) (by fun_prop)
    hSalt hq hdlogNeg ?_ ?_
  · filter_upwards [hnq, hg, hA, hDLog] with k hnqk hgk hAk hdk hS0
    exact exculp_zero_advice_lift hS0 hnqk hgk (A k) hAk hdk
  · filter_upwards [hnq, hg, hA, hDLog] with k hnqk hgk hAk hdk _
    exact airom_saltedTrsExculp_le_two_of_dlog_le (qSign := qSign k)
      (P := trsSearchBudget (S k) (Q k) k) hnqk hgk (A k) hAk
      (slack := ((k + 1 : ℕ) : ℝ)) (by positivity) (by simp [trsSearchBudget, Q])
      fun O σ => by exact_mod_cast hdk O σ

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
