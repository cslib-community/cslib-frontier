/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.Trace
public import Mathlib.Algebra.Module.Defs

/-!
# Salted Random-Oracle Dual-Key Stealth Addresses: Definitions and Correctness

This module defines the salted random-oracle dual-key stealth address protocol over a module
`(G, g)` with random oracle `H : Salt x G -> F`:

* Recipient keys: view key `(v, V = v * g)` and spend key `(b, B = b * g)`.
* Sender announcement under public salt `a : Salt` and ephemeral scalar `r : F`:
  `Send(a, (V, B), r) = (r * g, B + H(a, r * V) * g)`.
* View-key-only recipient scanning: `Scan(a, v, B, R) = B + H(a, v * R) * g`.
* Spend-key derivation: `DeriveSpendKey(a, v, b, R) = b + H(a, v * R)`.

Also defines the recipient unlinkability experiments and `AI-ROM` games (`saltedStealthRealExp`,
`saltedStealthRandExp`, `saltedStealthDDHRandExp`), the trapdoor-free `CDH` extraction game
`saltedStealthCDHGame`, the faithful spend-key unforgeability experiment against view-key holders
(`saltedStealthSpendExp`, passing the full announcement `(R, P)` including `stealthAddr`), the
genuine discrete-log experiment (`saltedStealthDLogExp`, passing `B = b * g` only with no
experiment oracle query), the `+1`-query reduction (`spendToDLogOnline`, `spendToDLogAdversary`),
and their query bounds.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedStealthAddr.SaltedStealthDomain`: oracle domain `Salt x G`.
* `Cslib.Crypto.AIROM.SaltedStealthAddr.SaltedStealthMetaAddr`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.SaltedStealthAnnouncement`: meta-address and payment
  announcement records.
* `Cslib.Crypto.AIROM.SaltedStealthAddr.SaltedStealthUnlinkChallenge`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.SaltedStealthSpendChallenge`: game challenge records.
* `Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthSend`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthScan`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthCheck`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthDeriveSpendKey`: protocol algorithms.
* `Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthRealExp`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthRandExp`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthDDHRandExp`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthCDHGame`: unlinkability and target games.
* `Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthSpendExp`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthDLogExp`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.spendToDLogOnline`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.spendToDLogAdversary`: spend-key unforgeability,
  discrete-log experiment, and tight `+1`-query reduction.

## Main results

* `Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthScan_send`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthCheck_send`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthDeriveSpendKey_smul`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthScan_eq_deriveSpendKey_smul`: exact scanning
  and spend-key derivation correctness (`B + H(a, r * V) * g = (b + H(a, v * R)) * g`).
* `Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthCheck_eq_true_iff`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthSend_addr_injective`: check characterization
  and hash-to-address injectivity.
* `Cslib.Crypto.AIROM.SaltedStealthAddr.isQueryBounded_saltedStealthRealExp`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.isQueryBounded_saltedStealthRandExp`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.isQueryBounded_saltedStealthDDHRandExp`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.isQueryBounded_saltedStealthSpendExp`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.isQueryBounded_spendToDLogOnline`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.isQueryBounded_spendToDLogAdversary`,
  `Cslib.Crypto.AIROM.SaltedStealthAddr.isQueryBounded_saltedStealthDLogExp`: query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedStealthAddr

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Domain, Records, and Adversary Interfaces -/

/-- Random oracle domain `Salt x G` for salted dual-key stealth addresses. -/
public abbrev SaltedStealthDomain (Salt G : Type) : Type := Salt × G

/-- Public recipient meta-address `(V, B) = (v * g, b * g)`. -/
public structure SaltedStealthMetaAddr (G : Type) where
  /-- Public view key `V = v * g`. -/
  viewPK : G
  /-- Public spend key `B = b * g`. -/
  spendPK : G
  deriving DecidableEq

/-- Sender payment announcement `(R, P) = (r * g, B + H(a, r * V) * g)`. -/
public structure SaltedStealthAnnouncement (G : Type) where
  /-- Ephemeral public key `R = r * g`. -/
  ephemPK : G
  /-- Derived one-time stealth address `P`. -/
  stealthAddr : G
  deriving DecidableEq

/-- Challenge input for the recipient unlinkability game. -/
public structure SaltedStealthUnlinkChallenge (Salt G : Type) where
  /-- Public per-protocol salt `a`. -/
  salt : Salt
  /-- Recipient public view key `V = v * g`. -/
  viewPK : G
  /-- Recipient public spend key `B = b * g`. -/
  spendPK : G
  /-- Sender ephemeral public key `R = r * g`. -/
  ephemPK : G
  /-- Candidate stealth address `P` (real or fresh uniform in `G`). -/
  stealthAddr : G
  deriving DecidableEq

/-- Challenge input for the view-key-holder spend-key unforgeability game, including the full
published announcement `(R, P)`. -/
public structure SaltedStealthSpendChallenge (Salt F G : Type) where
  /-- Public per-protocol salt `a`. -/
  salt : Salt
  /-- Recipient secret view key `v`. -/
  viewSK : F
  /-- Recipient public spend key `B = b * g`. -/
  spendPK : G
  /-- Sender ephemeral public key `R = r * g`. -/
  ephemPK : G
  /-- Published one-time stealth address `P = B + H(a, v * R) * g`. -/
  stealthAddr : G
  deriving DecidableEq

/-- Online adversary callback for recipient unlinkability. -/
public abbrev SaltedStealthUnlinkOnline (Salt F G : Type) : Type :=
  SaltedStealthUnlinkChallenge Salt G →
    ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) Bool

/-- `(S, T)`-`AI-ROM` adversary for recipient unlinkability. -/
public abbrev SaltedStealthUnlinkAdversary (Salt F G : Type) (S : ℕ) : Type :=
  AIROMAdversary (SaltedStealthDomain Salt G) F S (SaltedStealthUnlinkChallenge Salt G) Bool

/-- Online adversary callback for spend-key unforgeability against a view-key holder. -/
public abbrev SaltedStealthSpendOnline (Salt F G : Type) : Type :=
  SaltedStealthSpendChallenge Salt F G →
    ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) F

/-- `(S, T)`-`AI-ROM` adversary for spend-key unforgeability against a view-key holder. -/
public abbrev SaltedStealthSpendAdversary (Salt F G : Type) (S : ℕ) : Type :=
  AIROMAdversary (SaltedStealthDomain Salt G) F S (SaltedStealthSpendChallenge Salt F G) F

/-- Online adversary callback for the discrete-log game (challenge `B = b * g` only). -/
public abbrev SaltedStealthDLogOnline (Salt F G : Type) : Type :=
  G → ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) F

/-- `(S, T)`-`AI-ROM` adversary for the discrete-log game (challenge `B = b * g` only). -/
public abbrev SaltedStealthDLogAdversary (Salt F G : Type) (S : ℕ) : Type :=
  AIROMAdversary (SaltedStealthDomain Salt G) F S G F

/-! ### Protocol Algorithms and Exact Correctness -/

section Protocol

variable {Salt F G : Type} [CommRing F] [AddCommGroup G] [Module F G]

/-- Sender stealth-address generation `(r * g, B + H(a, r * V) * g)`. -/
@[expose] public def saltedStealthSend (g : G) (H : SaltedStealthDomain Salt G → F)
    (a : Salt) (metaAddr : SaltedStealthMetaAddr G) (r : F) : SaltedStealthAnnouncement G :=
  ⟨r • g, metaAddr.spendPK + H (a, r • metaAddr.viewPK) • g⟩

/-- View-key-only recipient stealth-address computation `B + H(a, v * R) * g`. -/
@[expose] public def saltedStealthScan (g : G) (H : SaltedStealthDomain Salt G → F)
    (a : Salt) (v : F) (spendPK ephemPK : G) : G :=
  spendPK + H (a, v • ephemPK) • g

/-- Boolean view-key-only recipient scanning predicate. -/
@[expose] public def saltedStealthCheck [DecidableEq G] (g : G)
    (H : SaltedStealthDomain Salt G → F) (a : Salt) (v : F) (spendPK : G)
    (ann : SaltedStealthAnnouncement G) : Bool :=
  decide (ann.stealthAddr = saltedStealthScan g H a v spendPK ann.ephemPK)

/-- Recipient one-time spend-key derivation `b + H(a, v * R)`. -/
@[expose] public def saltedStealthDeriveSpendKey (H : SaltedStealthDomain Salt G → F)
    (a : Salt) (v b : F) (ephemPK : G) : F :=
  b + H (a, v • ephemPK)

/-- Shared Diffie-Hellman symmetry `r * (v * g) = v * (r * g)`. -/
private theorem smul_comm_gen (g : G) (r v : F) : r • (v • g) = v • (r • g) := by
  rw [← mul_smul, mul_comm, mul_smul]

/-- Exact recipient scanning correctness: `B + H(a, v * R) * g = B + H(a, r * V) * g`. -/
@[simp] public theorem saltedStealthScan_send (g : G) (H : SaltedStealthDomain Salt G → F)
    (a : Salt) (v b r : F) :
    saltedStealthScan g H a v (b • g) (saltedStealthSend g H a ⟨v • g, b • g⟩ r).ephemPK =
      (saltedStealthSend g H a ⟨v • g, b • g⟩ r).stealthAddr := by
  simp only [saltedStealthScan, saltedStealthSend, smul_comm_gen g r v]

/-- Exact Boolean scanning correctness for honestly generated stealth announcements. -/
@[simp] public theorem saltedStealthCheck_send [DecidableEq G] (g : G)
    (H : SaltedStealthDomain Salt G → F) (a : Salt) (v b r : F) :
    saltedStealthCheck g H a v (b • g) (saltedStealthSend g H a ⟨v • g, b • g⟩ r) = true := by
  simp [saltedStealthCheck]

/-- Exact spend-key derivation correctness: `(b + H(a, v * R)) * g = B + H(a, r * V) * g`. -/
@[simp] public theorem saltedStealthDeriveSpendKey_smul (g : G)
    (H : SaltedStealthDomain Salt G → F) (a : Salt) (v b r : F) :
    saltedStealthDeriveSpendKey H a v b (r • g) • g =
      (saltedStealthSend g H a ⟨v • g, b • g⟩ r).stealthAddr := by
  simp only [saltedStealthDeriveSpendKey, saltedStealthSend, add_smul, smul_comm_gen g r v]

/-- Combined scanning and spend-key identity `B + H(a, r * V) * g = (b + H(a, v * R)) * g`. -/
public theorem saltedStealthScan_eq_deriveSpendKey_smul (g : G)
    (H : SaltedStealthDomain Salt G → F) (a : Salt) (v b r : F) :
    b • g + H (a, r • (v • g)) • g = (b + H (a, v • (r • g))) • g := by
  rw [add_smul, smul_comm_gen g r v]

/-- Exact characterization of `saltedStealthCheck` returning `true`. -/
public theorem saltedStealthCheck_eq_true_iff [DecidableEq G] (g : G)
    (H : SaltedStealthDomain Salt G → F) (a : Salt) (v : F) (spendPK : G)
    (ann : SaltedStealthAnnouncement G) :
    saltedStealthCheck g H a v spendPK ann = true ↔
      ann.stealthAddr = spendPK + H (a, v • ann.ephemPK) • g := by
  rw [saltedStealthCheck, saltedStealthScan, decide_eq_true_eq]

/-- Distinct oracle outputs produce distinct stealth addresses when `k |-> k * g` is injective. -/
public theorem saltedStealthSend_addr_injective (g : G)
    (hg : Function.Injective fun k : F => k • g)
    (H : SaltedStealthDomain Salt G → F) (a₁ a₂ : Salt) (metaAddr : SaltedStealthMetaAddr G)
    (r₁ r₂ : F)
    (heq : (saltedStealthSend g H a₁ metaAddr r₁).stealthAddr =
      (saltedStealthSend g H a₂ metaAddr r₂).stealthAddr) :
    H (a₁, r₁ • metaAddr.viewPK) = H (a₂, r₂ • metaAddr.viewPK) := by
  simp only [saltedStealthSend] at heq
  exact hg (add_left_cancel heq)

end Protocol

/-! ### Unlinkability, Spend-Key, and Target Experiments and Games -/

section Experiments

variable {Salt F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- Single-instance real unlinkability loop with fixed `(a, v, b, r)`. -/
@[expose] public noncomputable def saltedStealthRealLoop (g : G) (a : Salt) (v r : Fˣ) (b : F)
    (B : SaltedStealthUnlinkOnline Salt F G) :
    ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) Bool := do
  let h ← ProbOracleComp.query (a, ((r : F) * (v : F)) • g)
  B ⟨a, (v : F) • g, b • g, (r : F) • g, b • g + h • g⟩

/-- Single-instance ideal random-address unlinkability loop with fixed `(a, v, b, r)`. -/
@[expose] public noncomputable def saltedStealthRandLoop [Fintype G] (g : G) (a : Salt)
    (v r : Fˣ) (b : F) (B : SaltedStealthUnlinkOnline Salt F G) :
    ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) Bool := do
  let p ← ProbOracleComp.sample ($ᵗ G)
  B ⟨a, (v : F) • g, b • g, (r : F) • g, p⟩

/-- Single-instance random-DH-element loop used for the conditional `DDH` unlinkability hop. -/
@[expose] public noncomputable def saltedStealthDDHRandLoop [Fintype G] (g : G) (a : Salt)
    (v r : Fˣ) (b : F) (B : SaltedStealthUnlinkOnline Salt F G) :
    ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) Bool := do
  let z ← ProbOracleComp.sample ($ᵗ G)
  let h ← ProbOracleComp.query (a, z)
  B ⟨a, (v : F) • g, b • g, (r : F) • g, b • g + h • g⟩

/-- Single-instance spend-key unforgeability loop against a view-key holder observing the full
published announcement `(R, P)`. Queries `h <- H(a, (v * r) * g)` before invoking `B`. -/
@[expose] public noncomputable def saltedStealthSpendLoop [DecidableEq G] (g : G) (a : Salt)
    (v r : Fˣ) (b : F) (B : SaltedStealthSpendOnline Salt F G) :
    ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) Bool := do
  let h ← ProbOracleComp.query (a, ((v : F) * (r : F)) • g)
  let skP ← B ⟨a, (v : F), b • g, (r : F) • g, b • g + h • g⟩
  pure (decide (skP • g = b • g + h • g))

variable [Fintype Salt] [Nonempty Salt] [Fintype F] [DecidableEq F]

/-- Tight `+1`-query reduction from faithful spend-key unforgeability to discrete log: samples
`(a, v, r)`, queries `h <- H(a, (v * r) * g)`, forms `P = spendPK + h * g`, runs `B`, and outputs
`skP - h`. -/
@[expose] public noncomputable def spendToDLogOnline (g : G)
    (B : SaltedStealthSpendOnline Salt F G) : SaltedStealthDLogOnline Salt F G :=
  fun spendPK => do
    let a ← ProbOracleComp.sample ($ᵗ Salt)
    let v ← ProbOracleComp.sample ($ᵗ Fˣ)
    let r ← ProbOracleComp.sample ($ᵗ Fˣ)
    let h ← ProbOracleComp.query (a, ((v : F) * (r : F)) • g)
    let skP ← B ⟨a, (v : F), spendPK, (r : F) • g, spendPK + h • g⟩
    pure (skP - h)

/-- `(S, T)`-to-`(S, T + 1)` `AI-ROM` reduction from spend-key unforgeability to discrete log,
preserving the preprocessing advice `S` unchanged. -/
@[expose] public noncomputable def spendToDLogAdversary {S : ℕ} (g : G)
    (A : SaltedStealthSpendAdversary Salt F G S) : SaltedStealthDLogAdversary Salt F G S where
  preprocess := A.preprocess
  online σ := spendToDLogOnline g (A.online σ)

/-- Real recipient unlinkability experiment sampling `(a, v, b, r)` uniformly. -/
@[expose] public noncomputable def saltedStealthRealExp (g : G)
    (B : SaltedStealthUnlinkOnline Salt F G) :
    ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let v ← ProbOracleComp.sample ($ᵗ Fˣ)
  let b ← ProbOracleComp.sample ($ᵗ F)
  let r ← ProbOracleComp.sample ($ᵗ Fˣ)
  saltedStealthRealLoop g a v r b B

/-- Ideal random-address recipient unlinkability experiment sampling `(a, v, b, r)` uniformly. -/
@[expose] public noncomputable def saltedStealthRandExp [Fintype G] (g : G)
    (B : SaltedStealthUnlinkOnline Salt F G) :
    ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let v ← ProbOracleComp.sample ($ᵗ Fˣ)
  let b ← ProbOracleComp.sample ($ᵗ F)
  let r ← ProbOracleComp.sample ($ᵗ Fˣ)
  saltedStealthRandLoop g a v r b B

/-- Random-DH-element experiment for the conditional `DDH` unlinkability step. -/
@[expose] public noncomputable def saltedStealthDDHRandExp [Fintype G] (g : G)
    (B : SaltedStealthUnlinkOnline Salt F G) :
    ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let v ← ProbOracleComp.sample ($ᵗ Fˣ)
  let b ← ProbOracleComp.sample ($ᵗ F)
  let r ← ProbOracleComp.sample ($ᵗ Fˣ)
  saltedStealthDDHRandLoop g a v r b B

/-- Spend-key unforgeability experiment against view-key holders. -/
@[expose] public noncomputable def saltedStealthSpendExp [DecidableEq G] (g : G)
    (B : SaltedStealthSpendOnline Salt F G) :
    ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let v ← ProbOracleComp.sample ($ᵗ Fˣ)
  let b ← ProbOracleComp.sample ($ᵗ F)
  let r ← ProbOracleComp.sample ($ᵗ Fˣ)
  saltedStealthSpendLoop g a v r b B

/-- Discrete-log experiment: samples `b <- F` uniformly, invokes `B (b * g)` with no oracle query
by the experiment, and accepts iff `b' * g = b * g`. -/
@[expose] public noncomputable def saltedStealthDLogExp [DecidableEq G] (g : G)
    (B : SaltedStealthDLogOnline Salt F G) :
    ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) Bool := do
  let b ← ProbOracleComp.sample ($ᵗ F)
  let b' ← B (b • g)
  pure (decide (b' • g = b • g))

/-- Trapdoor-free query-extraction `CDH` target game for recipient unlinkability: samples
`(a, v, b, r, p)`, oracle `H <- O.toPMF`, and query index `idx <- Fin T`, traces `B`'s queries on
`(a, v * g, b * g, r * g, p)`, and accepts iff the logged second coordinate matches
`(r * v) * g`. Returns `PMF.pure false` when `T = 0`. Bounding this game directly yields an
intermediate reduction step (#25914), not a standalone computational `CDH` assumption. -/
@[expose] public noncomputable def saltedStealthCDHGame [DecidableEq Salt]
    [Fintype G] [DecidableEq G] {P : ℕ}
    (g : G) (T : ℕ) (O : BitFixingOracle (SaltedStealthDomain Salt G) F P)
    (B : SaltedStealthUnlinkOnline Salt F G) : Game :=
  if hT : 0 < T then
    haveI : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
    evalAgainstOracle O.toPMF do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let v ← ProbOracleComp.sample ($ᵗ Fˣ)
      let b ← ProbOracleComp.sample ($ᵗ F)
      let r ← ProbOracleComp.sample ($ᵗ Fˣ)
      let p ← ProbOracleComp.sample ($ᵗ G)
      let trace := OracleComp.traceHandler
        (ProbOracleComp.query (spec := fun _ : SaltedStealthDomain Salt G => F))
        (fun d _ => [d])
      let (_, log) ←
        (ProbOracleComp.simulateState trace
          (B ⟨a, (v : F) • g, b • g, (r : F) • g, p⟩)).run []
      let idx ← ProbOracleComp.sample ($ᵗ Fin T)
      pure (decide ((log.map Prod.snd).getD idx.val 0 = ((r : F) * (v : F)) • g))
  else PMF.pure false

/-- When `T = 0`, `saltedStealthCDHGame` has zero success probability. -/
@[simp] public theorem saltedStealthCDHGame_zero_queries [DecidableEq Salt]
    [Fintype G] [DecidableEq G] {P : ℕ}
    (g : G) (O : BitFixingOracle (SaltedStealthDomain Salt G) F P)
    (B : SaltedStealthUnlinkOnline Salt F G) :
    Game.succProbability (saltedStealthCDHGame g 0 O B) = 0 := by
  simp [saltedStealthCDHGame, Game.succProbability]

section Games

variable [DecidableEq Salt] [Fintype G] [DecidableEq G]

/-- The `AI-ROM` real recipient unlinkability game. -/
@[expose] public noncomputable def saltedStealthRealGame {S : ℕ} (g : G)
    (A : SaltedStealthUnlinkAdversary Salt F G S) : Game :=
  airomGame (saltedStealthRealExp g) A

/-- The `AI-ROM` ideal random-address recipient unlinkability game. -/
@[expose] public noncomputable def saltedStealthRandGame {S : ℕ} (g : G)
    (A : SaltedStealthUnlinkAdversary Salt F G S) : Game :=
  airomGame (saltedStealthRandExp g) A

/-- The `AI-ROM` random-DH-element game for the conditional `DDH` unlinkability step. Bounding the
distinguishing advantage against this game directly yields an intermediate reduction step (#25914),
not a standalone computational `DDH` assumption. -/
@[expose] public noncomputable def saltedStealthDDHRandGame {S : ℕ} (g : G)
    (A : SaltedStealthUnlinkAdversary Salt F G S) : Game :=
  airomGame (saltedStealthDDHRandExp g) A

/-- The `AI-ROM` spend-key unforgeability game against view-key holders. -/
@[expose] public noncomputable def saltedStealthSpendGame {S : ℕ} (g : G)
    (A : SaltedStealthSpendAdversary Salt F G S) : Game :=
  airomGame (saltedStealthSpendExp g) A

/-- The `AI-ROM` discrete-log target game (challenge `B = b * g` only, no experiment oracle query).
Bounding this game directly yields an intermediate reduction step (#25914), not a standalone
computational `DLog` assumption. -/
@[expose] public noncomputable def saltedStealthDLogGame {S : ℕ} (g : G)
    (A : SaltedStealthDLogAdversary Salt F G S) : Game :=
  airomGame (saltedStealthDLogExp g) A

end Games

/-! ### Query Bounds -/

omit [AddCommGroup G] [Module F G] in
private theorem isQueryBounded_sample4 {α : Type} {Q : ℕ}
    (loop : Salt → Fˣ → F → Fˣ → ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) α)
    (hloop : ∀ a v b r, (loop a v b r).IsQueryBounded Q) :
    (do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let v ← ProbOracleComp.sample ($ᵗ Fˣ)
      let b ← ProbOracleComp.sample ($ᵗ F)
      let r ← ProbOracleComp.sample ($ᵗ Fˣ)
      loop a v b r).IsQueryBounded Q :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := Q) fun a =>
    ((IsQueryBounded.sample ($ᵗ Fˣ)).bind (m := Q) fun v =>
      ((IsQueryBounded.sample ($ᵗ F)).bind (m := Q) fun b =>
        ((IsQueryBounded.sample ($ᵗ Fˣ)).bind (m := Q) fun r =>
          hloop a v b r).mono (Nat.zero_add Q).le).mono
        (Nat.zero_add Q).le).mono (Nat.zero_add Q).le).mono (Nat.zero_add Q).le

/-- `saltedStealthRealExp` lifts a `T`-query adversary to `T + 1` queries. -/
public theorem isQueryBounded_saltedStealthRealExp {T : ℕ} (g : G)
    {B : SaltedStealthUnlinkOnline Salt F G} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedStealthRealExp g B).IsQueryBounded (T + 1) :=
  isQueryBounded_sample4 (fun a v b r => saltedStealthRealLoop g a v r b B) fun a v b r =>
    ((IsQueryBounded.query (a, ((r : F) * (v : F)) • g)).bind (m := T) fun h =>
      hB ⟨a, (v : F) • g, b • g, (r : F) • g, b • g + h • g⟩).mono (by omega)

/-- `saltedStealthRandExp` preserves a `T`-query budget. -/
public theorem isQueryBounded_saltedStealthRandExp [Fintype G] {T : ℕ} (g : G)
    {B : SaltedStealthUnlinkOnline Salt F G} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedStealthRandExp g B).IsQueryBounded T :=
  isQueryBounded_sample4 (fun a v b r => saltedStealthRandLoop g a v r b B) fun a v b r =>
    ((IsQueryBounded.sample ($ᵗ G)).bind (m := T) fun p =>
      hB ⟨a, (v : F) • g, b • g, (r : F) • g, p⟩).mono (Nat.zero_add T).le

/-- `saltedStealthDDHRandExp` lifts a `T`-query adversary to `T + 1` queries. -/
public theorem isQueryBounded_saltedStealthDDHRandExp [Fintype G] {T : ℕ} (g : G)
    {B : SaltedStealthUnlinkOnline Salt F G} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedStealthDDHRandExp g B).IsQueryBounded (T + 1) :=
  isQueryBounded_sample4 (fun a v b r => saltedStealthDDHRandLoop g a v r b B) fun a v b r =>
    ((IsQueryBounded.sample ($ᵗ G)).bind (m := T + 1) fun z =>
      ((IsQueryBounded.query (a, z)).bind (m := T) fun h =>
        hB ⟨a, (v : F) • g, b • g, (r : F) • g, b • g + h • g⟩).mono (by omega)).mono
      (Nat.zero_add _).le

/-- `saltedStealthSpendExp` lifts a `T`-query adversary to `T + 1` queries. -/
public theorem isQueryBounded_saltedStealthSpendExp [DecidableEq G] {T : ℕ} (g : G)
    {B : SaltedStealthSpendOnline Salt F G} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedStealthSpendExp g B).IsQueryBounded (T + 1) :=
  isQueryBounded_sample4 (fun a v b r => saltedStealthSpendLoop g a v r b B) fun a v b r =>
    ((IsQueryBounded.query (a, ((v : F) * (r : F)) • g)).bind (m := T) fun h =>
      ((hB ⟨a, (v : F), b • g, (r : F) • g, b • g + h • g⟩).bind (m := 0) fun skP =>
        .pure (decide (skP • g = b • g + h • g)) 0).mono (Nat.add_zero T).le).mono (by omega)

/-- `spendToDLogOnline` lifts a `T`-query spend-key adversary to a `(T + 1)`-query discrete-log
adversary. -/
public theorem isQueryBounded_spendToDLogOnline {T : ℕ} (g : G)
    {B : SaltedStealthSpendOnline Salt F G} (hB : ∀ c, (B c).IsQueryBounded T) (spendPK : G) :
    (spendToDLogOnline g B spendPK).IsQueryBounded (T + 1) := by
  unfold spendToDLogOnline
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + 1) fun a => ?_).mono
    (Nat.zero_add _).le
  refine ((IsQueryBounded.sample ($ᵗ Fˣ)).bind (m := T + 1) fun v => ?_).mono
    (Nat.zero_add _).le
  refine ((IsQueryBounded.sample ($ᵗ Fˣ)).bind (m := T + 1) fun r => ?_).mono
    (Nat.zero_add _).le
  refine ((IsQueryBounded.query (a, ((v : F) * (r : F)) • g)).bind (m := T) fun h => ?_).mono
    (by omega)
  exact ((hB ⟨a, (v : F), spendPK, (r : F) • g, spendPK + h • g⟩).bind (m := 0) fun skP =>
    .pure (skP - h) 0).mono (Nat.add_zero T).le

/-- `spendToDLogAdversary` lifts an `(S, T)`-`AI-ROM` spend-key adversary to an
`(S, T + 1)`-`AI-ROM` discrete-log adversary. -/
public theorem isQueryBounded_spendToDLogAdversary {S T : ℕ} (g : G)
    {A : SaltedStealthSpendAdversary Salt F G S} (hA : A.IsQueryBounded T) :
    (spendToDLogAdversary g A).IsQueryBounded (T + 1) :=
  AIROMAdversary.isQueryBounded_of_forall fun σ spendPK =>
    isQueryBounded_spendToDLogOnline g (hA.online_bounded σ) spendPK

omit [Fintype Salt] [Nonempty Salt] [DecidableEq F] in
/-- `saltedStealthDLogExp` preserves a `T`-query budget (no oracle query by the experiment). -/
public theorem isQueryBounded_saltedStealthDLogExp [DecidableEq G] {T : ℕ} (g : G)
    {B : SaltedStealthDLogOnline Salt F G} (hB : ∀ spendPK, (B spendPK).IsQueryBounded T) :
    (saltedStealthDLogExp g B).IsQueryBounded T :=
  ((IsQueryBounded.sample ($ᵗ F)).bind (m := T) fun b =>
    ((hB (b • g)).bind (m := 0) fun b' =>
      .pure (decide (b' • g = b • g)) 0).mono (Nat.add_zero T).le).mono (Nat.zero_add T).le

end Experiments

end Cslib.Crypto.AIROM.SaltedStealthAddr
