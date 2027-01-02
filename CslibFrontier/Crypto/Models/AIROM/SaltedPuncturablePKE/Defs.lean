/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Security
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount

/-!
# Salted Random-Oracle Tag-Puncturable PKE: Definitions and Correctness

This module defines an exact tag-puncturable hashed-ElGamal public-key encryption scheme over a
cyclic `ZMod q`-module `(G, g)`, finite tag space `Tag`, message space `BitString mLen`, and
tag-domain-separated salted random oracle `H : Salt x Tag x G x G x G -> BitString mLen`:

* Key generation samples `x : Tag -> ZMod q` uniformly, yielding public key `pk t = x t smul g`
  and full secret key `sk t = some (x t)`.
* Puncturing `punc sk tag` deletes the secret scalar at `tag` (`none`), and `puncList sk tags`
  iteratively punctures every tag in `tags`.
* Encryption under public salt `a`, public key `pk`, tag `tag`, and ephemeral scalar `r : ZMod q`
  produces `(tag, r smul g, m + H (a, tag, pk tag, r smul g, r smul pk tag))`.
* Decryption checks `sk ct.tag`: returning `none` if punctured, or
  `some (ct.body + H (a, ct.tag, x smul g, ct.head, x smul ct.head))` otherwise.

It also defines the adaptive forward-secret punctured `IND$-CPA` and left-vs-right `IND-CPA`
(`PUN-IND$-CPA` and `PUN-IND-CPA`) experiments and `AI-ROM` games, where stage 1 receives
`(a, pk)` and adaptively picks the challenge tag `tag*`, an additional punctured tag list `extra`,
and the challenge message request, and stage 2 receives the full punctured secret key
`puncList (some . x) (tag* :: extra)` (exposing `x t` for every `t` outside `tag* :: extra`)
together with the challenge ciphertext under `tag*`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.SaltedPunPKEDomain`: oracle domain
  `Salt x Tag x G x G x G`.
* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.SaltedPunPKECiphertext`: tagged ciphertext
  `(tag, head, body)`.
* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.SaltedPunPKEKey`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.SaltedPunPKEPublicKey`: punctured secret-key table and
  per-tag public-key vector.
* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.punKeyGen`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.punc`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.puncList`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.saltedPunPKEEncrypt`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.saltedPunPKEDecrypt`: scheme algorithms.
* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.SaltedPunPKEReq`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.SaltedPunPKEOnline`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.SaltedPunPKEAdversary`: adversary interface.
* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.saltedPunPKERealExp`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.saltedPunPKERandExp`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.saltedPunPKELRExp`: adaptive `PUN-IND$-CPA` and
  `PUN-IND-CPA` experiments.
* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.saltedPunPKERealGame`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.saltedPunPKERandGame`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.saltedPunPKELRGame`: corresponding `AI-ROM` games.
* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.punDomainEquiv`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.liftPunQuery`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.WrapPunState`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.wrapPunToECIES`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.saltedPunPKEExtractCDHExperiment`: `SaltedECIES` domain
  reindexing, tag-guessing reduction wrapper, and query-extraction `CDH` experiment.

## Main results

* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.punc_comm`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.punc_idem`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.puncList_apply`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.puncList_append`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.puncList_congr_mem`: algebraic properties of puncturing.
* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.saltedPunPKEDecrypt_encrypt_of_not_mem`: exact
  decryption correctness on unpunctured tags.
* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.saltedPunPKEDecrypt_of_mem`: exact rejection soundness
  on punctured tags.
* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.saltedPunPKEEncrypt_eq_ecies`: exact correspondence
  with `SaltedECIES.saltedECIESEncrypt`.
* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.run_liftPunQuery`: oracle-simulation identity for
  `liftPunQuery`.
* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.isQueryBounded_saltedPunPKERealExp`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.isQueryBounded_saltedPunPKERandExp`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.isQueryBounded_saltedPunPKELRExp`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.isQueryBounded_wrapPunToECIES`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.isQueryBounded_saltedPunPKEExtractCDHExperiment`: query
  bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedPuncturablePKE

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Domain, Keys, Algorithms, and Correctness -/

/-- Tag-domain-separated salted random oracle domain `Salt x Tag x G x G x G`. -/
public abbrev SaltedPunPKEDomain (Salt Tag G : Type) : Type :=
  Salt × Tag × G × G × G

/-- Ciphertext `(tag, r smul g, m + H(a, tag, pk tag, r smul g, r smul pk tag))`. -/
public structure SaltedPunPKECiphertext (Tag G : Type) (mLen : ℕ) where
  /-- Tag under which the message was encrypted. -/
  tag : Tag
  /-- Ephemeral group element `r smul g`. -/
  head : G
  /-- Masked message `m + H(a, tag, pk tag, r smul g, r smul pk tag)`. -/
  body : BitString mLen
  deriving DecidableEq

/-- Puncturable secret-key table mapping each tag to `some x` (active) or `none` (punctured). -/
public abbrev SaltedPunPKEKey (Tag : Type) (q : ℕ) : Type :=
  Tag → Option (ZMod q)

/-- Per-tag public key mapping each tag `t` to `x t smul g`. -/
public abbrev SaltedPunPKEPublicKey (Tag G : Type) : Type :=
  Tag → G

/-- Construct the public/secret key pair from a per-tag scalar family `x : Tag -> ZMod q`. -/
@[expose] public def punKeyGen {Tag G : Type} {q : ℕ} [SMul (ZMod q) G]
    (g : G) (x : Tag → ZMod q) : SaltedPunPKEPublicKey Tag G × SaltedPunPKEKey Tag q :=
  (fun t => x t • g, fun t => some (x t))

/-- Puncture a secret-key table at a single tag `tag`. -/
@[expose] public def punc {Tag : Type} {q : ℕ} [DecidableEq Tag]
    (sk : SaltedPunPKEKey Tag q) (tag : Tag) : SaltedPunPKEKey Tag q :=
  fun t => if t = tag then none else sk t

/-- Iteratively puncture a secret-key table at every tag in `tags`. -/
@[expose] public def puncList {Tag : Type} {q : ℕ} [DecidableEq Tag]
    (sk : SaltedPunPKEKey Tag q) (tags : List Tag) : SaltedPunPKEKey Tag q :=
  tags.foldl punc sk

/-- Puncturing two tags commutes. -/
public theorem punc_comm {Tag : Type} {q : ℕ} [DecidableEq Tag]
    (sk : SaltedPunPKEKey Tag q) (t₁ t₂ : Tag) :
    punc (punc sk t₁) t₂ = punc (punc sk t₂) t₁ := by
  funext t
  by_cases h1 : t = t₁ <;> by_cases h2 : t = t₂ <;> simp [punc, h1, h2]

/-- Puncturing the same tag twice is idempotent. -/
@[simp] public theorem punc_idem {Tag : Type} {q : ℕ} [DecidableEq Tag]
    (sk : SaltedPunPKEKey Tag q) (tag : Tag) :
    punc (punc sk tag) tag = punc sk tag := by
  funext t
  by_cases h : t = tag <;> simp [punc, h]

/-- Pointwise characterization of `puncList`: `none` on `tags`, unchanged elsewhere. -/
@[simp] public theorem puncList_apply {Tag : Type} {q : ℕ} [DecidableEq Tag]
    (sk : SaltedPunPKEKey Tag q) (tags : List Tag) (t : Tag) :
    puncList sk tags t = if t ∈ tags then none else sk t := by
  induction tags generalizing sk with
  | nil => simp [puncList]
  | cons hd tl ih =>
    simp only [puncList, List.foldl_cons, List.mem_cons]
    change puncList (punc sk hd) tl t = _
    rw [ih]
    by_cases htl : t ∈ tl
    · simp [htl]
    · by_cases hhd : t = hd <;> simp [htl, hhd, punc]

/-- Puncturing a concatenated list equals puncturing sequentially. -/
public theorem puncList_append {Tag : Type} {q : ℕ} [DecidableEq Tag]
    (sk : SaltedPunPKEKey Tag q) (xs ys : List Tag) :
    puncList sk (xs ++ ys) = puncList (puncList sk xs) ys := by
  simp [puncList, List.foldl_append]

/-- `puncList` depends only on tag membership, not order or duplicates. -/
public theorem puncList_congr_mem {Tag : Type} {q : ℕ} [DecidableEq Tag]
    (sk : SaltedPunPKEKey Tag q) {xs ys : List Tag} (h : ∀ t, t ∈ xs ↔ t ∈ ys) :
    puncList sk xs = puncList sk ys := by
  funext t
  simp [h t]

/-- Salted tag-puncturable hashed-ElGamal encryption with explicit ephemeral scalar `r`. -/
@[expose] public def saltedPunPKEEncrypt {Salt Tag G : Type} {q mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (H : SaltedPunPKEDomain Salt Tag G → BitString mLen)
    (a : Salt) (pk : SaltedPunPKEPublicKey Tag G) (tag : Tag) (r : ZMod q)
    (m : BitString mLen) : SaltedPunPKECiphertext Tag G mLen :=
  ⟨tag, r • g, m + H (a, tag, pk tag, r • g, r • pk tag)⟩

/-- On any fixed tag `tag`, `saltedPunPKEEncrypt` agrees with `SaltedECIES.saltedECIESEncrypt`
on the `tag`-slice of `H`. -/
public theorem saltedPunPKEEncrypt_eq_ecies {Salt Tag G : Type} {q mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (H : SaltedPunPKEDomain Salt Tag G → BitString mLen)
    (a : Salt) (pk : SaltedPunPKEPublicKey Tag G) (tag : Tag) (r : ZMod q)
    (m : BitString mLen) :
    let eciesCt := SaltedECIES.saltedECIESEncrypt g
      (fun d => H (d.1, tag, d.2)) a (pk tag) r m
    saltedPunPKEEncrypt g H a pk tag r m = ⟨tag, eciesCt.1, eciesCt.2⟩ := rfl

/-- Salted tag-puncturable hashed-ElGamal decryption; returns `none` if `ct.tag` is punctured. -/
@[expose] public def saltedPunPKEDecrypt {Salt Tag G : Type} {q mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (H : SaltedPunPKEDomain Salt Tag G → BitString mLen)
    (a : Salt) (sk : SaltedPunPKEKey Tag q) (ct : SaltedPunPKECiphertext Tag G mLen) :
    Option (BitString mLen) :=
  match sk ct.tag with
  | none => none
  | some x => some (ct.body + H (a, ct.tag, x • g, ct.head, x • ct.head))

/-- **Exact Unpunctured Decryption Correctness.** Decrypting an honest ciphertext under any
secret key punctured on `tags` with `tag not in tags` recovers `some m`. -/
public theorem saltedPunPKEDecrypt_encrypt_of_not_mem {Salt Tag G : Type} {q mLen : ℕ}
    [DecidableEq Tag] [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (H : SaltedPunPKEDomain Salt Tag G → BitString mLen)
    (a : Salt) (x : Tag → ZMod q) (tags : List Tag) {tag : Tag} (hnot : tag ∉ tags)
    (r : ZMod q) (m : BitString mLen) :
    saltedPunPKEDecrypt g H a (puncList (fun t => some (x t)) tags)
      (saltedPunPKEEncrypt g H a (fun t => x t • g) tag r m) = some m := by
  have hdh : r • (x tag • g) = x tag • (r • g) := by
    rw [← mul_smul, mul_comm, mul_smul]
  simp only [saltedPunPKEDecrypt, saltedPunPKEEncrypt, puncList_apply, hnot, ↓reduceIte, hdh]
  exact congrArg some (BitString.add_cancel_right m _)

/-- **Exact Punctured-Tag Rejection Soundness.** Decrypting any ciphertext whose tag lies in
`tags` under `puncList sk tags` returns `none`. -/
@[simp] public theorem saltedPunPKEDecrypt_of_mem {Salt Tag G : Type} {q mLen : ℕ}
    [DecidableEq Tag] [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (H : SaltedPunPKEDomain Salt Tag G → BitString mLen)
    (a : Salt) (sk : SaltedPunPKEKey Tag q) (tags : List Tag)
    {ct : SaltedPunPKECiphertext Tag G mLen} (hmem : ct.tag ∈ tags) :
    saltedPunPKEDecrypt g H a (puncList sk tags) ct = none := by
  simp [saltedPunPKEDecrypt, puncList_apply, hmem]

/-! ### Adaptive Forward-Secret `PUN-IND$-CPA` and `PUN-IND-CPA` Experiments and Games -/

/-- Stage-1 challenge request: target tag `tag*`, additional punctured tags `extra`, and payload
request `req`. -/
public abbrev SaltedPunPKEReq (Tag Req : Type) : Type :=
  Tag × List Tag × Req

/-- Online adversary callback for adaptive forward-secret `PUN-IND$-CPA` / `PUN-IND-CPA`.
Stage 1 receives `(a, pk, none)` and outputs `Sum.inl ((tag*, extra, req), st)` (or halts early
with `Sum.inr b`). Stage 2 receives `(a, pk, some (st, sk*, ct*))`, where
`sk* = puncList (some . x) (tag* :: extra)`, and outputs `Sum.inr b`. -/
public abbrev SaltedPunPKEOnline (Salt Tag G State Req : Type) (q mLen : ℕ) : Type :=
  Salt × SaltedPunPKEPublicKey Tag G ×
    Option (State × SaltedPunPKEKey Tag q × SaltedPunPKECiphertext Tag G mLen) →
    ProbOracleComp (fun _ : SaltedPunPKEDomain Salt Tag G => BitString mLen)
      ((SaltedPunPKEReq Tag Req × State) ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive forward-secret puncturable PKE games. -/
public abbrev SaltedPunPKEAdversary (Salt Tag G State Req : Type) (q mLen S : ℕ) : Type :=
  AIROMAdversary (SaltedPunPKEDomain Salt Tag G) (BitString mLen) S
    (Salt × SaltedPunPKEPublicKey Tag G ×
      Option (State × SaltedPunPKEKey Tag q × SaltedPunPKECiphertext Tag G mLen))
    ((SaltedPunPKEReq Tag Req × State) ⊕ Bool)

section Experiments

variable {Salt Tag G State Req : Type} {q mLen : ℕ}
  [DecidableEq Tag] [AddCommGroup G] [Module (ZMod q) G]

/-- Single-challenge real adaptive forward-secret `PUN-IND$-CPA` loop with message selector
`sel`. -/
@[expose] public def saltedPunPKERealLoop (g : G) (sel : Req → BitString mLen)
    (a : Salt) (x : Tag → ZMod q) (r : ZMod q)
    (B : SaltedPunPKEOnline Salt Tag G State Req q mLen) :
    ProbOracleComp (fun _ : SaltedPunPKEDomain Salt Tag G => BitString mLen) Bool := do
  let pk : SaltedPunPKEPublicKey Tag G := fun t => x t • g
  match ← B (a, pk, none) with
  | Sum.inr b => pure b
  | Sum.inl ((tag, extra, req), st) =>
    let u := r • g
    let pad ← ProbOracleComp.query (a, tag, pk tag, u, (r * x tag) • g)
    let skStar := puncList (fun t => some (x t)) (tag :: extra)
    match ← B (a, pk, some (st, skStar, ⟨tag, u, sel req + pad⟩)) with
    | Sum.inr b => pure b
    | Sum.inl _ => pure false

/-- Single-challenge ideal random-ciphertext adaptive forward-secret `PUN-IND$-CPA` loop. -/
@[expose] public noncomputable def saltedPunPKERandLoop (g : G)
    (a : Salt) (x : Tag → ZMod q) (r : ZMod q)
    (B : SaltedPunPKEOnline Salt Tag G State Req q mLen) :
    ProbOracleComp (fun _ : SaltedPunPKEDomain Salt Tag G => BitString mLen) Bool := do
  let pk : SaltedPunPKEPublicKey Tag G := fun t => x t • g
  match ← B (a, pk, none) with
  | Sum.inr b => pure b
  | Sum.inl ((tag, extra, _), st) =>
    let u := r • g
    let body ← ProbOracleComp.sample ($ᵗ BitString mLen)
    let skStar := puncList (fun t => some (x t)) (tag :: extra)
    match ← B (a, pk, some (st, skStar, ⟨tag, u, body⟩)) with
    | Sum.inr b => pure b
    | Sum.inl _ => pure false

variable [Fintype Salt] [Nonempty Salt] [Fintype Tag] [NeZero q]

/-- Adaptive forward-secret real `PUN-IND$-CPA` experiment with selector `sel`. -/
@[expose] public noncomputable def saltedPunPKERealExp (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (g : G) (sel : Req → BitString mLen) (B : SaltedPunPKEOnline Salt Tag G State Req q mLen) :
    ProbOracleComp (fun _ : SaltedPunPKEDomain Salt Tag G => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ (Tag → ZMod q))
  let r ← ProbOracleComp.sample ($ᵗ ZMod q)
  saltedPunPKERealLoop g sel a x r B

/-- Adaptive forward-secret ideal random-ciphertext `PUN-IND$-CPA` experiment. -/
@[expose] public noncomputable def saltedPunPKERandExp (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (g : G) (B : SaltedPunPKEOnline Salt Tag G State Req q mLen) :
    ProbOracleComp (fun _ : SaltedPunPKEDomain Salt Tag G => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ (Tag → ZMod q))
  let r ← ProbOracleComp.sample ($ᵗ ZMod q)
  saltedPunPKERandLoop g a x r B

/-- Adaptive forward-secret left-vs-right `PUN-IND-CPA` experiment (`false` left, `true` right). -/
@[expose] public noncomputable def saltedPunPKELRExp (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (g : G) (side : Bool)
    (B : SaltedPunPKEOnline Salt Tag G State (BitString mLen × BitString mLen) q mLen) :
    ProbOracleComp (fun _ : SaltedPunPKEDomain Salt Tag G => BitString mLen) Bool :=
  saltedPunPKERealExp q g (fun p => if side then p.2 else p.1) B

section Games

variable [DecidableEq Salt] [Fintype G] [DecidableEq G]

/-- `AI-ROM` real `PUN-IND$-CPA` game. -/
@[expose] public noncomputable def saltedPunPKERealGame {S : ℕ} (q : ℕ) [NeZero q]
    [Module (ZMod q) G]
    (g : G) (A : SaltedPunPKEAdversary Salt Tag G State (BitString mLen) q mLen S) :
    Game :=
  airomGame (saltedPunPKERealExp q g id) A

/-- `AI-ROM` ideal random-ciphertext `PUN-IND$-CPA` game. -/
@[expose] public noncomputable def saltedPunPKERandGame {S : ℕ} (q : ℕ) [NeZero q]
    [Module (ZMod q) G]
    (g : G) (A : SaltedPunPKEAdversary Salt Tag G State (BitString mLen) q mLen S) :
    Game :=
  airomGame (saltedPunPKERandExp q g) A

/-- `AI-ROM` left-vs-right `PUN-IND-CPA` game (`false` left, `true` right). -/
@[expose] public noncomputable def saltedPunPKELRGame {S : ℕ} (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (g : G) (side : Bool)
    (A : SaltedPunPKEAdversary Salt Tag G State (BitString mLen × BitString mLen) q mLen S) :
    Game :=
  airomGame (saltedPunPKELRExp q g side) A

end Games

/-! ### Query Bounds -/

omit [DecidableEq Tag] [AddCommGroup G] [Fintype Salt] [Nonempty Salt] [Fintype Tag] in
private theorem isQueryBounded_stage2_out {T : ℕ}
    (p : ProbOracleComp (fun _ : SaltedPunPKEDomain Salt Tag G => BitString mLen)
      ((SaltedPunPKEReq Tag Req × State) ⊕ Bool))
    (hp : p.IsQueryBounded T) :
    (p >>= fun r =>
      match r with | Sum.inr b => pure b | Sum.inl _ => pure false).IsQueryBounded T :=
  (hp.bind (m := 0) fun r => by cases r <;> exact .pure _ 0).mono (Nat.add_zero T).le

/-- `saltedPunPKERealExp` makes at most `2 * T + 1` oracle queries. -/
public theorem isQueryBounded_saltedPunPKERealExp {T : ℕ} (g : G) (sel : Req → BitString mLen)
    {B : SaltedPunPKEOnline Salt Tag G State Req q mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPunPKERealExp q g sel B).IsQueryBounded (2 * T + 1) := by
  unfold saltedPunPKERealExp saltedPunPKERealLoop
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := 2 * T + 1) fun a =>
    ((IsQueryBounded.sample ($ᵗ (Tag → ZMod q))).bind (m := 2 * T + 1) fun x =>
      ((IsQueryBounded.sample ($ᵗ ZMod q)).bind (m := 2 * T + 1) fun r =>
        ((hB (a, fun t => x t • g, none)).bind (m := T + 1) fun r1 => by
          cases r1 with
          | inr b => exact OracleComp.IsCostBounded.pure b (T + 1)
          | inl p =>
            rcases p with ⟨⟨tag, extra, req⟩, st⟩
            have hq := IsQueryBounded.query
              (spec := fun _ : SaltedPunPKEDomain Salt Tag G => BitString mLen)
              (a, tag, x tag • g, r • g, (r * x tag) • g)
            exact (hq.bind (m := T) fun _ => isQueryBounded_stage2_out _ (hB _)).mono (by omega)
        ).mono (by omega)).mono (by omega)).mono (by omega)).mono (by omega)

/-- `saltedPunPKERandExp` makes at most `2 * T` oracle queries. -/
public theorem isQueryBounded_saltedPunPKERandExp {T : ℕ} (g : G)
    {B : SaltedPunPKEOnline Salt Tag G State Req q mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPunPKERandExp q g B).IsQueryBounded (2 * T) := by
  unfold saltedPunPKERandExp saltedPunPKERandLoop
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := 2 * T) fun a =>
    ((IsQueryBounded.sample ($ᵗ (Tag → ZMod q))).bind (m := 2 * T) fun x =>
      ((IsQueryBounded.sample ($ᵗ ZMod q)).bind (m := 2 * T) fun r =>
        ((hB (a, fun t => x t • g, none)).bind (m := T) fun r1 => by
          cases r1 with
          | inr b => exact OracleComp.IsCostBounded.pure b T
          | inl p =>
            rcases p with ⟨⟨tag, extra, _⟩, st⟩
            exact ((IsQueryBounded.sample ($ᵗ BitString mLen)).bind (m := T) fun _ =>
              isQueryBounded_stage2_out _ (hB _)).mono (by omega)
        ).mono (by omega)).mono (by omega)).mono (by omega)).mono (by omega)

/-- `saltedPunPKELRExp` makes at most `2 * T + 1` oracle queries. -/
public theorem isQueryBounded_saltedPunPKELRExp {T : ℕ} (g : G) (side : Bool)
    {B : SaltedPunPKEOnline Salt Tag G State (BitString mLen × BitString mLen) q mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPunPKELRExp q g side B).IsQueryBounded (2 * T + 1) :=
  isQueryBounded_saltedPunPKERealExp g _ hB

end Experiments

/-! ### Domain Reindexing and `SaltedECIES` Reduction Wrapper -/

/-- Reassociation equivalence between `SaltedECIESDomain (Salt x Tag) G` and
`SaltedPunPKEDomain Salt Tag G`. -/
@[expose] public def punDomainEquiv (Salt Tag G : Type) :
    SaltedECIES.SaltedECIESDomain (Salt × Tag) G ≃ SaltedPunPKEDomain Salt Tag G where
  toFun
    | ((a, t), p, u, w) => (a, t, p, u, w)
  invFun
    | (a, t, p, u, w) => ((a, t), p, u, w)
  left_inv
    | ((_, _), _, _, _) => rfl
  right_inv
    | (_, _, _, _, _) => rfl

/-- Lift a puncturable-PKE oracle computation to `SaltedECIESDomain (Salt x Tag) G` along
`punDomainEquiv`. -/
@[expose] public noncomputable def liftPunQuery {Salt Tag G α : Type} {mLen : ℕ}
    (prog : ProbOracleComp (fun _ : SaltedPunPKEDomain Salt Tag G => BitString mLen) α) :
    ProbOracleComp (fun _ : SaltedECIES.SaltedECIESDomain (Salt × Tag) G => BitString mLen) α :=
  ProbOracleComp.simulate
    (fun d => ProbOracleComp.query ((punDomainEquiv Salt Tag G).symm d)) prog

/-- Running `liftPunQuery prog` against `H . punDomainEquiv` agrees with running `prog` against
`H`. -/
public theorem run_liftPunQuery {Salt Tag G α : Type} {mLen : ℕ}
    (H : SaltedPunPKEDomain Salt Tag G → BitString mLen)
    (prog : ProbOracleComp (fun _ : SaltedPunPKEDomain Salt Tag G => BitString mLen) α) :
    (liftPunQuery prog).run (fun d => pure (H (punDomainEquiv Salt Tag G d))) =
      prog.run (fun d => pure (H d)) := by
  simp only [liftPunQuery, run_simulate, run_query, Equiv.apply_symm_apply]

/-- State carried from stage 1 to stage 2 by `wrapPunToECIES`. -/
public abbrev WrapPunState (Tag G State : Type) (q : ℕ) : Type :=
  SaltedPunPKEPublicKey Tag G × SaltedPunPKEKey Tag q × State

/-- Wrap an adaptive puncturable-PKE adversary `B` into a `SaltedECIESOnline (Salt x Tag) G`
adversary that embeds the single-key DH challenge at tag `g*`, samples independent keys for all
other tags, reveals `puncList (some . xRest) (g* :: extra)` when `tag* = g*`, and outputs a
uniform coin otherwise. -/
@[expose] public noncomputable def wrapPunToECIES {Salt Tag G State Req : Type} {q mLen : ℕ}
    [Fintype Tag] [DecidableEq Tag] [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g : G) (B : SaltedPunPKEOnline Salt Tag G State Req q mLen) :
    SaltedECIES.SaltedECIESOnline (Salt × Tag) G (WrapPunState Tag G State q) Req mLen
  | ((a, gStar), pkStar, none) => do
    let xRest ← ProbOracleComp.sample ($ᵗ (Tag → ZMod q))
    let pk : SaltedPunPKEPublicKey Tag G := fun t => if t = gStar then pkStar else xRest t • g
    match ← liftPunQuery (B (a, pk, none)) with
    | Sum.inr b => pure (Sum.inr b)
    | Sum.inl ((tag, extra, req), st) =>
      if tag = gStar then
        let skStar := puncList (fun t => some (xRest t)) (gStar :: extra)
        pure (Sum.inl (req, (pk, skStar, st)))
      else
        let b ← ProbOracleComp.sample ($ᵗ Bool)
        pure (Sum.inr b)
  | ((a, gStar), _, some ((pk, skStar, st), (u, body))) => do
    match ← liftPunQuery (B (a, pk, some (st, skStar, ⟨gStar, u, body⟩))) with
    | Sum.inr b => pure (Sum.inr b)
    | Sum.inl _ => pure (Sum.inr false)

/-- `wrapPunToECIES` preserves the per-stage query bound `T`. -/
public theorem isQueryBounded_wrapPunToECIES {Salt Tag G State Req : Type} {q mLen T : ℕ}
    [Fintype Tag] [DecidableEq Tag] [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g : G) {B : SaltedPunPKEOnline Salt Tag G State Req q mLen}
    (hB : ∀ c, (B c).IsQueryBounded T)
    (c : (Salt × Tag) × G × Option (WrapPunState Tag G State q × G × BitString mLen)) :
    (wrapPunToECIES g B c).IsQueryBounded T := by
  have hlift {α : Type}
      {p : ProbOracleComp (fun _ : SaltedPunPKEDomain Salt Tag G => BitString mLen) α}
      (hp : p.IsQueryBounded T) : (liftPunQuery p).IsQueryBounded T :=
    IsQueryBounded.simulate (fun _ => IsQueryBounded.query _) hp
  rcases c with ⟨⟨a, gStar⟩, pkStar, _ | ⟨⟨pk, skStar, st⟩, ⟨u, body⟩⟩⟩
  · dsimp only [wrapPunToECIES]
    refine ((IsQueryBounded.sample ($ᵗ (Tag → ZMod q))).bind (m := T) fun _ =>
      ((hlift (hB (a, _, none))).bind (m := 0) fun r1 => by
        cases r1 with
        | inr b => exact OracleComp.IsCostBounded.pure (Sum.inr b) 0
        | inl p =>
          rcases p with ⟨⟨tag, _, _⟩, _⟩
          by_cases htag : tag = gStar
          · simp only [htag, ↓reduceIte]
            exact OracleComp.IsCostBounded.pure _ 0
          · simp only [htag, ↓reduceIte]
            exact ((IsQueryBounded.sample ($ᵗ Bool)).bind (m := 0) fun b =>
              OracleComp.IsCostBounded.pure (Sum.inr b) 0).mono (by omega)).mono (by omega)
    ).mono (by omega)
  · dsimp only [wrapPunToECIES]
    refine ((hlift (hB (a, pk, some (st, skStar, ⟨gStar, u, body⟩)))).bind (m := 0) fun r2 => by
      cases r2 <;> exact OracleComp.IsCostBounded.pure _ 0).mono (by omega)

-- negative-witness: exempt (proof-built CDH query-extraction experiment, cf. #25914)
/-- Query-extraction `CDH` experiment for salted tag-puncturable PKE, built directly from
`SaltedECIES.saltedECIESExtractCDHExperiment` and `wrapPunToECIES`. -/
@[expose] public noncomputable def saltedPunPKEExtractCDHExperiment {Salt Tag G State Req : Type}
    {mLen : ℕ} [Fintype Salt] [Nonempty Salt] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    [AddCommGroup G] (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (g : G) (T : ℕ) (B : SaltedPunPKEOnline Salt Tag G State Req q mLen) :
    ProbOracleComp (fun _ : SaltedPunPKEDomain Salt Tag G => BitString mLen) Bool :=
  ProbOracleComp.simulate
    (fun d => ProbOracleComp.query (punDomainEquiv Salt Tag G d))
    (SaltedECIES.saltedECIESExtractCDHExperiment (Salt := Salt × Tag) q g T
      (wrapPunToECIES g B))

/-- `saltedPunPKEExtractCDHExperiment` makes at most `2 * T` oracle queries. -/
public theorem isQueryBounded_saltedPunPKEExtractCDHExperiment {Salt Tag G State Req : Type}
    {q mLen T : ℕ} [Fintype Salt] [Nonempty Salt] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g : G) {B : SaltedPunPKEOnline Salt Tag G State Req q mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPunPKEExtractCDHExperiment q g T B).IsQueryBounded (2 * T) :=
  IsQueryBounded.simulate (fun _ => IsQueryBounded.query _)
    (SaltedECIES.isQueryBounded_saltedCDHExperiment g
      (SaltedECIES.isQueryBounded_eciesToCDH (isQueryBounded_wrapPunToECIES g hB)))

end Cslib.Crypto.AIROM.SaltedPuncturablePKE
