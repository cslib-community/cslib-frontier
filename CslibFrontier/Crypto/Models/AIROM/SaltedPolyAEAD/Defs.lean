/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Probability.HashFamily

/-!
# Salted Random-Oracle Stream-Mask + Universal-Hash AEAD: Definitions

This module defines a domain-separated, nonce-based, salted random-oracle Encrypt-then-MAC AEAD
scheme (`SaltedPolyAEAD`) that derives a fresh one-time stream pad, a fresh one-time
universal-hash authentication key, and a fresh one-time additive tag mask for every nonce.

Unlike `SaltedAE` (generic Encrypt-then-MAC calling the random oracle directly on `(r, c)` with no
universal hash) and `SaltedGCM` (a single long-term AXU key shared across all nonces over
`BitString mLen`), `SaltedPolyAEAD` operates over arbitrary finite additive commutative groups
`Msg` and `Tag` and derives a fresh per-nonce authentication key `rk` via domain-separated queries
under public salt `a` and secret key `k`:

* `H (a, k, (.pad, iv))` supplies the one-time stream pad `p : Msg`.
* `H (a, k, (.authKey, iv))` supplies the one-time universal-hash key `rk : HK`.
* `H (a, k, (.tagMask, iv))` supplies the one-time additive tag mask `mask : Tag`.

Given an `eps`-almost-Delta-universal hash family `hash : HK -> AD x Msg -> Tag`
(`Cslib.Probability.IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash eps`), encryption outputs
`body = m + p` and `tag = hash rk (ad, body) + mask`. Decryption verifies `tag` before returning
`some (body - p)`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPolyAEAD.PolyAEADRole`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.PolyAEADInput`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.PolyAEADDomain`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.PolyAEADOut`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.PolyAEADCiphertext`: domain, codomain, and ciphertext types.
* `Cslib.Crypto.AIROM.SaltedPolyAEAD.polyAEADEnc`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.polyAEADDec`: scheme algorithms.
* `Cslib.Crypto.AIROM.SaltedPolyAEAD.PolyAEADQuery`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.PolyAEADReply`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.PolyAEADOnline`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.PolyAEADAdversary`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.PolyAEADCpaOnline`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.PolyAEADCpaAdversary`: adaptive adversary interfaces.
* `Cslib.Crypto.AIROM.SaltedPolyAEAD.polyAEADIntCtxtExp`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.polyAEADIntCtxtGame`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.polyAEADCpaRealExp`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.polyAEADCpaIdealExp`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.polyAEADCpaRealGame`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.polyAEADCpaIdealGame`: `INT-CTXT` and `IND$-CPA` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedPolyAEAD.polyAEADDec_enc`: exact decryption correctness.
* `Cslib.Crypto.AIROM.SaltedPolyAEAD.isQueryBounded_polyAEADIntCtxtExp`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.isQueryBounded_polyAEADCpaRealExp`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.isQueryBounded_polyAEADCpaIdealExp`: experiment query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedPolyAEAD

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Domain, Codomain, and Scheme Definitions -/

/-- Domain-separation role for per-nonce derivation from the salted random oracle. -/
public inductive PolyAEADRole : Type
  /-- Derive the one-time additive stream pad in `Msg`. -/
  | pad
  /-- Derive the one-time universal-hash authentication key in `HK`. -/
  | authKey
  /-- Derive the one-time additive tag-masking pad in `Tag`. -/
  | tagMask
  deriving DecidableEq

/-- Equivalence between `PolyAEADRole` and `Fin 3`. -/
@[expose] public def PolyAEADRole.equivFin3 : PolyAEADRole ≃ Fin 3 where
  toFun
    | .pad => 0
    | .authKey => 1
    | .tagMask => 2
  invFun
    | ⟨0, _⟩ => .pad
    | ⟨1, _⟩ => .authKey
    | ⟨2, _⟩ => .tagMask
  left_inv r := by
    cases r
    · rfl
    · rfl
    · rfl
  right_inv i := by
    fin_cases i
    · rfl
    · rfl
    · rfl

public instance : Fintype PolyAEADRole :=
  Fintype.ofEquiv (Fin 3) PolyAEADRole.equivFin3.symm

/-- Per-`(salt, key)` oracle input pairing a domain-separation role with a nonce. -/
public abbrev PolyAEADInput (N : Type) : Type := PolyAEADRole × N

/-- Full domain of the salted random oracle `H(a, k, (role, iv))`. -/
public abbrev PolyAEADDomain (Salt K N : Type) : Type := Salt × K × PolyAEADInput N

/-- Structured oracle codomain carrying the pad, universal-hash key, and tag mask. -/
public structure PolyAEADOut (Msg HK Tag : Type) : Type where
  /-- Stream pad output (read on `PolyAEADRole.pad`). -/
  pad : Msg
  /-- One-time universal-hash key output (read on `PolyAEADRole.authKey`). -/
  authKey : HK
  /-- Additive tag mask output (read on `PolyAEADRole.tagMask`). -/
  tagMask : Tag
  deriving DecidableEq

/-- Equivalence between `PolyAEADOut Msg HK Tag` and `Msg x HK x Tag`. -/
@[expose] public def PolyAEADOut.equivProd (Msg HK Tag : Type) :
    PolyAEADOut Msg HK Tag ≃ Msg × HK × Tag where
  toFun o := (o.pad, o.authKey, o.tagMask)
  invFun p :=
    let (m, rk, t) := p
    ⟨m, rk, t⟩
  left_inv o := by
    cases o
    rfl
  right_inv p := by
    rcases p with ⟨m, rk, t⟩
    rfl

public instance {Msg HK Tag : Type} [Fintype Msg] [Fintype HK] [Fintype Tag] :
    Fintype (PolyAEADOut Msg HK Tag) :=
  Fintype.ofEquiv (Msg × HK × Tag) (PolyAEADOut.equivProd Msg HK Tag).symm

public instance {Msg HK Tag : Type} [Nonempty Msg] [Nonempty HK] [Nonempty Tag] :
    Nonempty (PolyAEADOut Msg HK Tag) :=
  ⟨⟨Classical.arbitrary Msg, Classical.arbitrary HK, Classical.arbitrary Tag⟩⟩

/-- Ciphertext consisting of nonce, associated data, masked body, and authentication tag. -/
public structure PolyAEADCiphertext (N AD Msg Tag : Type) : Type where
  /-- Nonce supplied for encryption. -/
  nonce : N
  /-- Public associated data authenticated alongside `body`. -/
  ad : AD
  /-- Masked plaintext `m + pad`. -/
  body : Msg
  /-- Authentication tag `hash rk (ad, body) + mask`. -/
  tag : Tag
  deriving DecidableEq

/-- Salted stream-mask + universal-hash encryption with nonce `iv` and associated data `ad`. -/
@[expose] public def polyAEADEnc {Salt K N AD Msg HK Tag : Type} [Add Msg] [Add Tag]
    (hash : HK → AD × Msg → Tag) (a : Salt) (k : K)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (iv : N) (ad : AD) (m : Msg) : PolyAEADCiphertext N AD Msg Tag :=
  let p := (H (a, k, (.pad, iv))).pad
  let rk := (H (a, k, (.authKey, iv))).authKey
  let mask := (H (a, k, (.tagMask, iv))).tagMask
  let c := m + p
  ⟨iv, ad, c, hash rk (ad, c) + mask⟩

/-- Salted stream-mask + universal-hash decryption: verify the tag before unmasking `body`. -/
@[expose] public def polyAEADDec {Salt K N AD Msg HK Tag : Type}
    [Sub Msg] [Add Tag] [DecidableEq Tag]
    (hash : HK → AD × Msg → Tag) (a : Salt) (k : K)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (ct : PolyAEADCiphertext N AD Msg Tag) : Option Msg :=
  let rk := (H (a, k, (.authKey, ct.nonce))).authKey
  let mask := (H (a, k, (.tagMask, ct.nonce))).tagMask
  if ct.tag = hash rk (ct.ad, ct.body) + mask then
    let p := (H (a, k, (.pad, ct.nonce))).pad
    some (ct.body - p)
  else none

/-- **Correctness.** Decrypting an honestly encrypted ciphertext always recovers `some m`. -/
@[simp] public theorem polyAEADDec_enc {Salt K N AD Msg HK Tag : Type}
    [AddCommGroup Msg] [Add Tag] [DecidableEq Tag]
    (hash : HK → AD × Msg → Tag) (a : Salt) (k : K)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (iv : N) (ad : AD) (m : Msg) :
    polyAEADDec hash a k H (polyAEADEnc hash a k H iv ad m) = some m := by
  simp [polyAEADDec, polyAEADEnc]

/-! ### Adaptive Security Experiments and Games -/

/-- One adaptive query issued by an `INT-CTXT` adversary with private state `State`. -/
public inductive PolyAEADQuery (N AD Msg Tag State : Type) : Type
  /-- Request encryption of `msg` with nonce `iv` and associated data `ad`. -/
  | enc (iv : N) (ad : AD) (msg : Msg) (st : State)
  /-- Request verification of `ct`. -/
  | dec (ct : PolyAEADCiphertext N AD Msg Tag) (st : State)

/-- Reply returned by the `INT-CTXT` experiment (`none` on reused-nonce `enc` and on `dec`). -/
public abbrev PolyAEADReply (N AD Msg Tag : Type) : Type :=
  Option (PolyAEADCiphertext N AD Msg Tag) ⊕ Option Msg

/-- Online callback type for a `q`-query adaptive `INT-CTXT` adversary. -/
public abbrev PolyAEADOnline (Salt K N AD Msg HK Tag State : Type) : Type :=
  Salt × Option (State × PolyAEADReply N AD Msg Tag) →
    ProbOracleComp (fun _ : PolyAEADDomain Salt K N => PolyAEADOut Msg HK Tag)
      (PolyAEADQuery N AD Msg Tag State ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive `SaltedPolyAEAD` `INT-CTXT` games. -/
public abbrev PolyAEADAdversary (Salt K N AD Msg HK Tag State : Type) (S : ℕ) : Type :=
  AIROMAdversary (PolyAEADDomain Salt K N) (PolyAEADOut Msg HK Tag) S
    (Salt × Option (State × PolyAEADReply N AD Msg Tag))
    (PolyAEADQuery N AD Msg Tag State ⊕ Bool)

/-- Online callback type for a `q`-query adaptive `IND$-CPA` adversary. -/
public abbrev PolyAEADCpaOnline (Salt K N AD Msg HK Tag State : Type) : Type :=
  Salt × Option (State × Option (PolyAEADCiphertext N AD Msg Tag)) →
    ProbOracleComp (fun _ : PolyAEADDomain Salt K N => PolyAEADOut Msg HK Tag)
      ((N × AD × Msg × State) ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive `SaltedPolyAEAD` `IND$-CPA` games. -/
public abbrev PolyAEADCpaAdversary (Salt K N AD Msg HK Tag State : Type) (S : ℕ) : Type :=
  AIROMAdversary (PolyAEADDomain Salt K N) (PolyAEADOut Msg HK Tag) S
    (Salt × Option (State × Option (PolyAEADCiphertext N AD Msg Tag)))
    ((N × AD × Msg × State) ⊕ Bool)

/-- Adaptive `r`-query nonce-respecting `INT-CTXT` loop: `enc` returns `none` on repeated nonces
and otherwise encrypts and logs `ct`; `dec` returns `none` while latching `won` if `ct` is unlogged
and passes tag verification. -/
@[expose] public noncomputable def polyAEADIntCtxtLoop
    {Salt K N AD Msg HK Tag State : Type} [Add Msg] [Add Tag]
    (hash : HK → AD × Msg → Tag) (a : Salt) (k : K)
    (B : PolyAEADOnline Salt K N AD Msg HK Tag State) :
    ℕ → List (PolyAEADCiphertext N AD Msg Tag) →
      Option (State × PolyAEADReply N AD Msg Tag) → Bool →
      ProbOracleComp (fun _ : PolyAEADDomain Salt K N => PolyAEADOut Msg HK Tag) Bool
  | 0, _, _, won => pure won
  | r' + 1, log, st, won => open scoped Classical in do
    match ← B (a, st) with
    | .inr _ => pure won
    | .inl (.enc iv ad m st') =>
      if iv ∈ log.map PolyAEADCiphertext.nonce then
        polyAEADIntCtxtLoop hash a k B r' log (some (st', .inl none)) won
      else
        let oPad ← ProbOracleComp.query (a, k, (.pad, iv))
        let oKey ← ProbOracleComp.query (a, k, (.authKey, iv))
        let oMask ← ProbOracleComp.query (a, k, (.tagMask, iv))
        let c := m + oPad.pad
        let ct : PolyAEADCiphertext N AD Msg Tag :=
          ⟨iv, ad, c, hash oKey.authKey (ad, c) + oMask.tagMask⟩
        polyAEADIntCtxtLoop hash a k B r' (ct :: log) (some (st', .inl (some ct))) won
    | .inl (.dec ct st') =>
      let oKey ← ProbOracleComp.query (a, k, (.authKey, ct.nonce))
      let oMask ← ProbOracleComp.query (a, k, (.tagMask, ct.nonce))
      let ok := decide (ct ∉ log ∧ ct.tag = hash oKey.authKey (ct.ad, ct.body) + oMask.tagMask)
      polyAEADIntCtxtLoop hash a k B r' log (some (st', .inr none)) (won || ok)

/-- Salted `SaltedPolyAEAD` `INT-CTXT` experiment with `q` adaptive `enc`/`dec` queries. -/
@[expose] public noncomputable def polyAEADIntCtxtExp
    {Salt K N AD Msg HK Tag State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Add Msg] [Add Tag]
    (hash : HK → AD × Msg → Tag) (q : ℕ)
    (B : PolyAEADOnline Salt K N AD Msg HK Tag State) :
    ProbOracleComp (fun _ : PolyAEADDomain Salt K N => PolyAEADOut Msg HK Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  polyAEADIntCtxtLoop hash a k B q [] none false

/-- The `AI-ROM` `INT-CTXT` game for `SaltedPolyAEAD`. -/
@[expose] public noncomputable def polyAEADIntCtxtGame
    {Salt K N AD Msg HK Tag State : Type} {S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N]
    [Fintype Msg] [Nonempty Msg] [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    [Add Msg] [Add Tag]
    (hash : HK → AD × Msg → Tag) (q : ℕ)
    (A : PolyAEADAdversary Salt K N AD Msg HK Tag State S) : Game :=
  open scoped Classical in airomGame (polyAEADIntCtxtExp hash q) A

/-- Adaptive `r`-query nonce-respecting real `IND$-CPA` loop. -/
@[expose] public noncomputable def polyAEADCpaRealLoop
    {Salt K N AD Msg HK Tag State : Type} [Add Msg] [Add Tag]
    (hash : HK → AD × Msg → Tag) (a : Salt) (k : K)
    (B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State) :
    ℕ → List N → Option (State × Option (PolyAEADCiphertext N AD Msg Tag)) →
      ProbOracleComp (fun _ : PolyAEADDomain Salt K N => PolyAEADOut Msg HK Tag) Bool
  | 0, _, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, used, st => open scoped Classical in do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl (iv, ad, m, st') =>
      if iv ∈ used then
        polyAEADCpaRealLoop hash a k B r' used (some (st', none))
      else
        let oPad ← ProbOracleComp.query (a, k, (.pad, iv))
        let oKey ← ProbOracleComp.query (a, k, (.authKey, iv))
        let oMask ← ProbOracleComp.query (a, k, (.tagMask, iv))
        let c := m + oPad.pad
        let ct : PolyAEADCiphertext N AD Msg Tag :=
          ⟨iv, ad, c, hash oKey.authKey (ad, c) + oMask.tagMask⟩
        polyAEADCpaRealLoop hash a k B r' (iv :: used) (some (st', some ct))

/-- Adaptive `r`-query nonce-respecting ideal `IND$-CPA` loop returning uniform `(c, t)`. -/
@[expose] public noncomputable def polyAEADCpaIdealLoop
    {Salt K N AD Msg HK Tag State : Type}
    [Fintype Msg] [Nonempty Msg] [Fintype Tag] [Nonempty Tag]
    (a : Salt) (B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State) :
    ℕ → List N → Option (State × Option (PolyAEADCiphertext N AD Msg Tag)) →
      ProbOracleComp (fun _ : PolyAEADDomain Salt K N => PolyAEADOut Msg HK Tag) Bool
  | 0, _, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, used, st => open scoped Classical in do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl (iv, ad, _, st') =>
      if iv ∈ used then
        polyAEADCpaIdealLoop a B r' used (some (st', none))
      else
        let c ← ProbOracleComp.sample ($ᵗ Msg)
        let t ← ProbOracleComp.sample ($ᵗ Tag)
        polyAEADCpaIdealLoop a B r' (iv :: used) (some (st', some ⟨iv, ad, c, t⟩))

/-- Real `IND$-CPA` experiment for `SaltedPolyAEAD` with `q` adaptive queries. -/
@[expose] public noncomputable def polyAEADCpaRealExp
    {Salt K N AD Msg HK Tag State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Add Msg] [Add Tag]
    (hash : HK → AD × Msg → Tag) (q : ℕ)
    (B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State) :
    ProbOracleComp (fun _ : PolyAEADDomain Salt K N => PolyAEADOut Msg HK Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  polyAEADCpaRealLoop hash a k B q [] none

/-- Ideal `IND$-CPA` experiment for `SaltedPolyAEAD` with `q` adaptive queries. -/
@[expose] public noncomputable def polyAEADCpaIdealExp
    {Salt K N AD Msg HK Tag State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Msg] [Nonempty Msg] [Fintype Tag] [Nonempty Tag]
    (q : ℕ) (B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State) :
    ProbOracleComp (fun _ : PolyAEADDomain Salt K N => PolyAEADOut Msg HK Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  polyAEADCpaIdealLoop a B q [] none

/-- Real `AI-ROM` `IND$-CPA` game for `SaltedPolyAEAD`. -/
@[expose] public noncomputable def polyAEADCpaRealGame
    {Salt K N AD Msg HK Tag State : Type} {S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N]
    [Fintype Msg] [Nonempty Msg] [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    [Add Msg] [Add Tag]
    (hash : HK → AD × Msg → Tag) (q : ℕ)
    (A : PolyAEADCpaAdversary Salt K N AD Msg HK Tag State S) : Game :=
  open scoped Classical in airomGame (polyAEADCpaRealExp hash q) A

/-- Ideal `AI-ROM` `IND$-CPA` game for `SaltedPolyAEAD`. -/
@[expose] public noncomputable def polyAEADCpaIdealGame
    {Salt K N AD Msg HK Tag State : Type} {S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Fintype N]
    [Fintype Msg] [Nonempty Msg] [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    (q : ℕ) (A : PolyAEADCpaAdversary Salt K N AD Msg HK Tag State S) : Game :=
  open scoped Classical in airomGame (polyAEADCpaIdealExp q) A

/-! ### Query Bounds -/

section QueryBounds

variable {Salt K N AD Msg HK Tag State : Type} {q T : ℕ}

private theorem isQueryBounded_polyAEADIntCtxtLoop [Add Msg] [Add Tag]
    (hash : HK → AD × Msg → Tag) (a : Salt) (k : K)
    {B : PolyAEADOnline Salt K N AD Msg HK Tag State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (PolyAEADCiphertext N AD Msg Tag))
      (st : Option (State × PolyAEADReply N AD Msg Tag)) (won : Bool),
      (polyAEADIntCtxtLoop hash a k B r log st won).IsQueryBounded (r * (T + 3))
  | 0, _, _, won => by
    simpa [polyAEADIntCtxtLoop] using OracleComp.IsCostBounded.pure won 0
  | r' + 1, log, st, won => by
    unfold polyAEADIntCtxtLoop
    have heq : T + (3 + r' * (T + 3)) = (r' + 1) * (T + 3) := by ring
    refine ((hB (a, st)).bind (m := 3 + r' * (T + 3)) fun resp => ?_).mono heq.le
    cases resp with
    | inr _ => exact .pure won _
    | inl qry => cases qry with
      | enc iv ad m st' =>
        by_cases hmem : iv ∈ log.map PolyAEADCiphertext.nonce
        · simpa [hmem] using
            (isQueryBounded_polyAEADIntCtxtLoop hash a k hB r' log _ won).mono (by omega)
        · simp only [hmem, ↓reduceIte]
          rw [show 3 + r' * (T + 3) = 1 + (1 + (1 + r' * (T + 3))) by omega]
          refine (IsQueryBounded.query (spec := fun _ : PolyAEADDomain Salt K N =>
            PolyAEADOut Msg HK Tag) (a, k, (PolyAEADRole.pad, iv))).bind fun _ => ?_
          refine (IsQueryBounded.query (spec := fun _ : PolyAEADDomain Salt K N =>
            PolyAEADOut Msg HK Tag) (a, k, (PolyAEADRole.authKey, iv))).bind fun _ => ?_
          refine (IsQueryBounded.query (spec := fun _ : PolyAEADDomain Salt K N =>
            PolyAEADOut Msg HK Tag) (a, k, (PolyAEADRole.tagMask, iv))).bind fun _ => ?_
          exact isQueryBounded_polyAEADIntCtxtLoop hash a k hB r' _ _ won
      | dec ct st' =>
        refine ((IsQueryBounded.query (spec := fun _ : PolyAEADDomain Salt K N =>
          PolyAEADOut Msg HK Tag) (a, k, (PolyAEADRole.authKey, ct.nonce))).bind
          (m := 1 + r' * (T + 3)) fun _ => ?_).mono (by omega)
        exact (IsQueryBounded.query (spec := fun _ : PolyAEADDomain Salt K N =>
          PolyAEADOut Msg HK Tag) (a, k, (PolyAEADRole.tagMask, ct.nonce))).bind fun _ =>
          isQueryBounded_polyAEADIntCtxtLoop hash a k hB r' log _ _

/-- Query bound for `polyAEADIntCtxtExp`. -/
public theorem isQueryBounded_polyAEADIntCtxtExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Add Msg] [Add Tag]
    (hash : HK → AD × Msg → Tag)
    {B : PolyAEADOnline Salt K N AD Msg HK Tag State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (polyAEADIntCtxtExp hash q B).IsQueryBounded (q * (T + 3)) := by
  unfold polyAEADIntCtxtExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_polyAEADIntCtxtLoop hash a k hB q [] none false

private theorem isQueryBounded_polyAEADCpaRealLoop [Add Msg] [Add Tag]
    (hash : HK → AD × Msg → Tag) (a : Salt) (k : K)
    {B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (used : List N) (st : Option (State × Option (PolyAEADCiphertext N AD Msg Tag))),
      (polyAEADCpaRealLoop hash a k B r used st).IsQueryBounded ((r + 1) * (T + 3))
  | 0, _, st => by
    unfold polyAEADCpaRealLoop
    refine ((hB (a, st)).bind (m := 3) fun resp => ?_).mono (by simp)
    cases resp with
    | inl _ => exact .pure _ 3
    | inr _ => exact .pure _ 3
  | r' + 1, used, st => by
    unfold polyAEADCpaRealLoop
    have heq : T + (3 + (r' + 1) * (T + 3)) = (r' + 2) * (T + 3) := by ring
    refine ((hB (a, st)).bind (m := 3 + (r' + 1) * (T + 3)) fun resp => ?_).mono heq.le
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      rcases p with ⟨iv, ad, m, st'⟩
      by_cases hmem : iv ∈ used
      · simpa [hmem] using
          (isQueryBounded_polyAEADCpaRealLoop hash a k hB r' used _).mono (by omega)
      · simp only [hmem, ↓reduceIte]
        rw [show 3 + (r' + 1) * (T + 3) = 1 + (1 + (1 + (r' + 1) * (T + 3))) by omega]
        refine (IsQueryBounded.query (spec := fun _ : PolyAEADDomain Salt K N =>
          PolyAEADOut Msg HK Tag) (a, k, (PolyAEADRole.pad, iv))).bind fun _ => ?_
        refine (IsQueryBounded.query (spec := fun _ : PolyAEADDomain Salt K N =>
          PolyAEADOut Msg HK Tag) (a, k, (PolyAEADRole.authKey, iv))).bind fun _ => ?_
        refine (IsQueryBounded.query (spec := fun _ : PolyAEADDomain Salt K N =>
          PolyAEADOut Msg HK Tag) (a, k, (PolyAEADRole.tagMask, iv))).bind fun _ => ?_
        exact isQueryBounded_polyAEADCpaRealLoop hash a k hB r' _ _

private theorem isQueryBounded_polyAEADCpaIdealLoop
    [Fintype Msg] [Nonempty Msg] [Fintype Tag] [Nonempty Tag]
    (a : Salt) {B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (used : List N) (st : Option (State × Option (PolyAEADCiphertext N AD Msg Tag))),
      (polyAEADCpaIdealLoop a B r used st).IsQueryBounded ((r + 1) * (T + 3))
  | 0, _, st => by
    unfold polyAEADCpaIdealLoop
    refine ((hB (a, st)).bind (m := 3) fun resp => ?_).mono (by simp)
    cases resp with
    | inl _ => exact .pure _ 3
    | inr _ => exact .pure _ 3
  | r' + 1, used, st => by
    unfold polyAEADCpaIdealLoop
    have heq : T + (3 + (r' + 1) * (T + 3)) = (r' + 2) * (T + 3) := by ring
    refine ((hB (a, st)).bind (m := 3 + (r' + 1) * (T + 3)) fun resp => ?_).mono heq.le
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      rcases p with ⟨iv, ad, _, st'⟩
      by_cases hmem : iv ∈ used
      · simpa [hmem] using
          (isQueryBounded_polyAEADCpaIdealLoop a hB r' used _).mono (by omega)
      · simp only [hmem, ↓reduceIte]
        refine ((IsQueryBounded.sample ($ᵗ Msg)).bind fun _ =>
          (IsQueryBounded.sample ($ᵗ Tag)).bind fun _ =>
            isQueryBounded_polyAEADCpaIdealLoop a hB r' _ _).mono (by omega)

/-- Query bound for `polyAEADCpaRealExp`. -/
public theorem isQueryBounded_polyAEADCpaRealExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Add Msg] [Add Tag]
    (hash : HK → AD × Msg → Tag)
    {B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (polyAEADCpaRealExp hash q B).IsQueryBounded ((q + 1) * (T + 3)) := by
  unfold polyAEADCpaRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_polyAEADCpaRealLoop hash a k hB q [] none

/-- Query bound for `polyAEADCpaIdealExp`. -/
public theorem isQueryBounded_polyAEADCpaIdealExp
    [Fintype Salt] [Nonempty Salt] [Fintype Msg] [Nonempty Msg] [Fintype Tag] [Nonempty Tag]
    {B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (polyAEADCpaIdealExp q B).IsQueryBounded ((q + 1) * (T + 3)) := by
  unfold polyAEADCpaIdealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_polyAEADCpaIdealLoop a hB q [] none

end QueryBounds

end Cslib.Crypto.AIROM.SaltedPolyAEAD
