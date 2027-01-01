/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Salted Random-Oracle Deterministic Authenticated Key Wrapping: Definitions

This module defines a domain-separated synthetic-IV (SIV) salted random-oracle deterministic
authenticated key-wrapping scheme, its adaptive `INT-CTXT`, `IND$-CPA`, and `IND-CCA` games, and
query-bound lemmas used by `SaltedKeyWrap.IntCtxt`, `SaltedKeyWrap.IndCpa`, and
`SaltedKeyWrap.IndCca`.

A single salted RO `H : Salt x K x (BitString kLen + BitString kLen) -> BitString kLen` supplies
the synthetic IV `siv = H (a, wk, Sum.inl sk)` and mask `H (a, wk, Sum.inr siv)`. Wrapping outputs
`(siv, sk + H (a, wk, Sum.inr siv))`; unwrapping unmasks `sk` and checks `siv`. The `IND$-CPA` and
`IND-CCA` games suppress duplicate `wrap` inputs and decryption of previously returned ciphertexts.

## Main items

* `Cslib.Crypto.AIROM.saltedKeyWrap`, `Cslib.Crypto.AIROM.saltedKeyUnwrap`,
  `Cslib.Crypto.AIROM.saltedKeyUnwrap_wrap`, `Cslib.Crypto.AIROM.saltedKeyWrap_injective`.
* `Cslib.Crypto.AIROM.saltedKeyWrapIntCtxtGame`, `Cslib.Crypto.AIROM.saltedKeyWrapCcaRealGame`,
  `Cslib.Crypto.AIROM.saltedKeyWrapCcaIdealGame`, `Cslib.Crypto.AIROM.saltedKeyWrapCpaRealGame`,
  `Cslib.Crypto.AIROM.saltedKeyWrapCpaIdealGame`.
* `Cslib.Crypto.AIROM.saltedKeyWrapIntCtxt_succProbability_eq_zero_of_queries_zero`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Domain-Separated Salted SIV Key-Wrapping Scheme -/

/-- Per-`(salt, wrapping key)` oracle input: `Sum.inl sk` yields the synthetic IV (tag) and
`Sum.inr siv` yields the masking pad. -/
public abbrev SaltedKeyWrapInput (kLen : ℕ) : Type := BitString kLen ⊕ BitString kLen

/-- Full domain of the salted SIV key-wrapping random oracle `H(a, wk, x)`. -/
public abbrev SaltedKeyWrapDomain (Salt K : Type) (kLen : ℕ) : Type :=
  Salt × K × SaltedKeyWrapInput kLen

/-- Deterministic wrapped key consisting of a synthetic IV (tag) and masked key body. -/
public structure WrappedKey (kLen : ℕ) where
  /-- Synthetic IV / authentication tag `H (a, wk, Sum.inl sk)`. -/
  siv : BitString kLen
  /-- Masked secret key `sk + H (a, wk, Sum.inr siv)`. -/
  body : BitString kLen
  deriving DecidableEq

/-- Salted SIV key wrapping of secret key `sk` under salt `a` and wrapping key `wk`. -/
@[expose] public def saltedKeyWrap {Salt K : Type} {kLen : ℕ} (a : Salt) (wk : K)
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen) (sk : BitString kLen) :
    WrappedKey kLen :=
  let siv := H (a, wk, Sum.inl sk)
  ⟨siv, sk + H (a, wk, Sum.inr siv)⟩

/-- Salted SIV key unwrapping: unmask `body` using `siv` and verify the synthetic IV tag. -/
@[expose] public def saltedKeyUnwrap {Salt K : Type} {kLen : ℕ} (a : Salt) (wk : K)
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen) (ct : WrappedKey kLen) :
    Option (BitString kLen) :=
  let sk := ct.body + H (a, wk, Sum.inr ct.siv)
  if ct.siv = H (a, wk, Sum.inl sk) then some sk else none

/-- **Correctness.** Unwrapping an honestly wrapped key always recovers `some sk`. -/
@[simp] public theorem saltedKeyUnwrap_wrap {Salt K : Type} {kLen : ℕ} (a : Salt) (wk : K)
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen) (sk : BitString kLen) :
    saltedKeyUnwrap a wk H (saltedKeyWrap a wk H sk) = some sk := by
  simp [saltedKeyUnwrap, saltedKeyWrap, BitString.add_cancel_right]

/-- Salted SIV key wrapping is injective in the wrapped secret key. -/
public theorem saltedKeyWrap_injective {Salt K : Type} {kLen : ℕ} (a : Salt) (wk : K)
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen) :
    Function.Injective (saltedKeyWrap a wk H) := fun sk₁ sk₂ h => by
  have h' := congrArg (saltedKeyUnwrap a wk H) h
  simpa using h'

/-! ### Adaptive Security Experiments and Games -/

/-- One adaptive query issued by a key-wrap adversary with private state `State`. -/
public inductive SaltedKeyWrapQuery (kLen : ℕ) (State : Type) : Type
  /-- Request deterministic wrapping of `sk`, continuing with state `st`. -/
  | wrap (sk : BitString kLen) (st : State)
  /-- Request unwrapping of `ct`, continuing with state `st`. -/
  | unwrap (ct : WrappedKey kLen) (st : State)

/-- Oracle reply: an optional wrapped key for `wrap` (`none` on duplicate `sk`), or an optional
recovered secret key for `unwrap`. -/
public abbrev SaltedKeyWrapReply (kLen : ℕ) : Type :=
  Option (WrappedKey kLen) ⊕ Option (BitString kLen)

/-- Online key-wrap adversary callback type for a `q`-query adaptive experiment. -/
public abbrev SaltedKeyWrapOnline (Salt K State : Type) (kLen : ℕ) : Type :=
  Salt × Option (State × SaltedKeyWrapReply kLen) →
    ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen)
      (SaltedKeyWrapQuery kLen State ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive salted key-wrap games. -/
public abbrev SaltedKeyWrapAdversary (Salt K State : Type) (kLen S : ℕ) : Type :=
  AIROMAdversary (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) S
    (Salt × Option (State × SaltedKeyWrapReply kLen)) (SaltedKeyWrapQuery kLen State ⊕ Bool)

/-- Embed a wrap-only (`IND$-CPA`) online adversary into `SaltedKeyWrapOnline`. -/
@[expose] public def embedSaltedKeyWrapCpaOnline {Salt K State : Type} {kLen : ℕ}
    (B : Salt × Option (State × Option (WrappedKey kLen)) →
      ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen)
        ((BitString kLen × State) ⊕ Bool)) : SaltedKeyWrapOnline Salt K State kLen := fun c =>
  B (c.1, c.2.bind fun p => match p.2 with | .inl ct => some (p.1, ct) | .inr _ => none) >>=
    fun | .inl (sk, st') => pure (.inl (.wrap sk st')) | .inr b => pure (.inr b)

/-- Adaptive `r`-query `INT-CTXT` loop: `wrap sk` returns `none` if `sk` was already wrapped and
otherwise wraps and logs `(sk, ct)`; `unwrap ct` always returns `none` while latching `won` when
`ct` is unlogged and verifies under `saltedKeyUnwrap`. -/
@[expose] public noncomputable def saltedKeyWrapIntCtxtLoop {Salt K State : Type} {kLen : ℕ}
    (a : Salt) (wk : K) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ℕ → List (BitString kLen × WrappedKey kLen) →
      Option (State × SaltedKeyWrapReply kLen) → Bool →
      ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool
  | 0, _, _, won => pure won
  | r' + 1, log, st, won => do
    match ← B (a, st) with
    | .inr _ => pure won
    | .inl (.wrap sk st') =>
      if sk ∈ log.map Prod.fst then
        saltedKeyWrapIntCtxtLoop a wk B r' log (some (st', .inl none)) won
      else
        let siv ← ProbOracleComp.query (a, wk, Sum.inl sk)
        let pad ← ProbOracleComp.query (a, wk, Sum.inr siv)
        saltedKeyWrapIntCtxtLoop a wk B r' ((sk, ⟨siv, sk + pad⟩) :: log)
          (some (st', .inl (some ⟨siv, sk + pad⟩))) won
    | .inl (.unwrap ct st') =>
      let pad ← ProbOracleComp.query (a, wk, Sum.inr ct.siv)
      let siv' ← ProbOracleComp.query (a, wk, Sum.inl (ct.body + pad))
      saltedKeyWrapIntCtxtLoop a wk B r' log (some (st', .inr none))
        (won || decide (ct ∉ log.map Prod.snd ∧ siv' = ct.siv))

/-- Salted key-wrap `INT-CTXT` experiment with `q` adaptive `wrap`/`unwrap` queries. -/
@[expose] public noncomputable def saltedKeyWrapIntCtxtExp {Salt K State : Type} {kLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (q : ℕ) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let wk ← ProbOracleComp.sample ($ᵗ K)
  saltedKeyWrapIntCtxtLoop a wk B q [] none false

/-- The `AI-ROM` `INT-CTXT` game for salted SIV deterministic key wrapping. -/
@[expose] public noncomputable def saltedKeyWrapIntCtxtGame {Salt K State : Type} {kLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (q : ℕ) (A : SaltedKeyWrapAdversary Salt K State kLen S) : Game :=
  open scoped Classical in airomGame (saltedKeyWrapIntCtxtExp q) A

/-- Adaptive `r`-query real `IND-CCA` loop: `wrap sk` returns `none` on repeated `sk` and
otherwise returns `some (saltedKeyWrap a wk H sk)`; `unwrap ct` returns `none` on logged `ct` and
otherwise verifies `ct.siv` before returning `some sk'`. -/
@[expose] public noncomputable def saltedKeyWrapCcaRealLoop {Salt K State : Type} {kLen : ℕ}
    (a : Salt) (wk : K) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ℕ → List (BitString kLen × WrappedKey kLen) → Option (State × SaltedKeyWrapReply kLen) →
      ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool
  | 0, _, st => do match ← B (a, st) with | .inr b => pure b | .inl _ => pure false
  | r' + 1, log, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl (.wrap sk st') =>
      if sk ∈ log.map Prod.fst then saltedKeyWrapCcaRealLoop a wk B r' log (some (st', .inl none))
      else
        let siv ← ProbOracleComp.query (a, wk, Sum.inl sk)
        let pad ← ProbOracleComp.query (a, wk, Sum.inr siv)
        let ct : WrappedKey kLen := ⟨siv, sk + pad⟩
        saltedKeyWrapCcaRealLoop a wk B r' ((sk, ct) :: log) (some (st', .inl (some ct)))
    | .inl (.unwrap ct st') =>
      if ct ∈ log.map Prod.snd then saltedKeyWrapCcaRealLoop a wk B r' log (some (st', .inr none))
      else
        let pad ← ProbOracleComp.query (a, wk, Sum.inr ct.siv)
        let sk' := ct.body + pad
        let siv' ← ProbOracleComp.query (a, wk, Sum.inl sk')
        saltedKeyWrapCcaRealLoop a wk B r' log
          (some (st', .inr (if siv' = ct.siv then some sk' else none)))

/-- Adaptive `r`-query ideal `IND-CCA` loop: `wrap sk` returns `none` on repeated `sk` and a
uniform `WrappedKey kLen` otherwise; `unwrap` always returns `none`. -/
@[expose] public noncomputable def saltedKeyWrapCcaIdealLoop {Salt K State : Type} {kLen : ℕ}
    (a : Salt) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ℕ → List (BitString kLen) → Option (State × SaltedKeyWrapReply kLen) →
      ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool
  | 0, _, st => do match ← B (a, st) with | .inr b => pure b | .inl _ => pure false
  | r' + 1, skLog, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl (.wrap sk st') =>
      if sk ∈ skLog then saltedKeyWrapCcaIdealLoop a B r' skLog (some (st', .inl none))
      else
        let siv ← ProbOracleComp.sample ($ᵗ BitString kLen)
        let body ← ProbOracleComp.sample ($ᵗ BitString kLen)
        saltedKeyWrapCcaIdealLoop a B r' (sk :: skLog) (some (st', .inl (some ⟨siv, body⟩)))
    | .inl (.unwrap _ st') => saltedKeyWrapCcaIdealLoop a B r' skLog (some (st', .inr none))

/-- Real `IND-CCA` experiment for salted SIV key wrapping with `q` adaptive queries. -/
@[expose] public noncomputable def saltedKeyWrapCcaRealExp {Salt K State : Type} {kLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (q : ℕ) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let wk ← ProbOracleComp.sample ($ᵗ K)
  saltedKeyWrapCcaRealLoop a wk B q [] none

/-- Ideal `IND-CCA` experiment for salted SIV key wrapping with `q` adaptive queries. -/
@[expose] public noncomputable def saltedKeyWrapCcaIdealExp {Salt K State : Type} {kLen : ℕ}
    [Fintype Salt] [Nonempty Salt] (q : ℕ) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedKeyWrapCcaIdealLoop a B q [] none

/-- Real `AI-ROM` `IND-CCA` game for salted SIV key wrapping. -/
@[expose] public noncomputable def saltedKeyWrapCcaRealGame {Salt K State : Type} {kLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (q : ℕ) (A : SaltedKeyWrapAdversary Salt K State kLen S) : Game :=
  open scoped Classical in airomGame (saltedKeyWrapCcaRealExp q) A

/-- Ideal `AI-ROM` `IND-CCA` game for salted SIV key wrapping. -/
@[expose] public noncomputable def saltedKeyWrapCcaIdealGame {Salt K State : Type} {kLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K]
    (q : ℕ) (A : SaltedKeyWrapAdversary Salt K State kLen S) : Game :=
  open scoped Classical in airomGame (saltedKeyWrapCcaIdealExp q) A

/-- Real `IND$-CPA` experiment for a wrap-only adversary. -/
@[expose] public noncomputable def saltedKeyWrapCpaRealExp {Salt K State : Type} {kLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] (q : ℕ)
    (B : Salt × Option (State × Option (WrappedKey kLen)) →
      ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen)
        ((BitString kLen × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool :=
  saltedKeyWrapCcaRealExp q (embedSaltedKeyWrapCpaOnline B)

/-- Ideal `IND$-CPA` experiment for a wrap-only adversary. -/
@[expose] public noncomputable def saltedKeyWrapCpaIdealExp {Salt K State : Type} {kLen : ℕ}
    [Fintype Salt] [Nonempty Salt] (q : ℕ)
    (B : Salt × Option (State × Option (WrappedKey kLen)) →
      ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen)
        ((BitString kLen × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool :=
  saltedKeyWrapCcaIdealExp q (embedSaltedKeyWrapCpaOnline B)

/-- Real `AI-ROM` `IND$-CPA` game for a wrap-only adversary. -/
@[expose] public noncomputable def saltedKeyWrapCpaRealGame {Salt K State : Type} {kLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] (q : ℕ)
    (A : AIROMAdversary (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) S
      (Salt × Option (State × Option (WrappedKey kLen))) ((BitString kLen × State) ⊕ Bool)) :
    Game :=
  open scoped Classical in airomGame (saltedKeyWrapCpaRealExp q) A

/-- Ideal `AI-ROM` `IND$-CPA` game for a wrap-only adversary. -/
@[expose] public noncomputable def saltedKeyWrapCpaIdealGame {Salt K State : Type} {kLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] (q : ℕ)
    (A : AIROMAdversary (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) S
      (Salt × Option (State × Option (WrappedKey kLen))) ((BitString kLen × State) ⊕ Bool)) :
    Game :=
  open scoped Classical in airomGame (saltedKeyWrapCpaIdealExp q) A

/-- With zero adaptive queries, `INT-CTXT` success probability is identically `0`. -/
@[simp] public theorem saltedKeyWrapIntCtxt_succProbability_eq_zero_of_queries_zero
    {Salt K State : Type} {kLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (A : SaltedKeyWrapAdversary Salt K State kLen S) :
    Game.succProbability (saltedKeyWrapIntCtxtGame 0 A) = 0 := by
  simp [saltedKeyWrapIntCtxtGame, airomGame, saltedKeyWrapIntCtxtExp, saltedKeyWrapIntCtxtLoop,
    Game.succProbability]

/-! ### Query-Bound Helpers -/

section QueryBounds

variable {Salt K State : Type} {kLen q T : ℕ}

private theorem isQueryBounded_two_queries {x : SaltedKeyWrapDomain Salt K kLen}
    {y : BitString kLen → SaltedKeyWrapDomain Salt K kLen} {m : ℕ}
    {k : BitString kLen → BitString kLen →
      ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool}
    (hk : ∀ a b, (k a b).IsQueryBounded m) :
    (ProbOracleComp.query (spec := fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) x >>=
      fun a => ProbOracleComp.query
        (spec := fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) (y a) >>=
        k a).IsQueryBounded (2 + m) :=
  (show 2 + m = 1 + (1 + m) by omega) ▸
    (IsQueryBounded.query x).bind fun a => (IsQueryBounded.query (y a)).bind fun b => hk a b

private theorem isQueryBounded_saltedKeyWrapIntCtxtLoop
    (a : Salt) (wk : K) {B : SaltedKeyWrapOnline Salt K State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (BitString kLen × WrappedKey kLen))
      (st : Option (State × SaltedKeyWrapReply kLen)) (won : Bool),
      (saltedKeyWrapIntCtxtLoop a wk B r log st won).IsQueryBounded (r * (T + 2))
  | 0, _, _, won => by simpa [saltedKeyWrapIntCtxtLoop] using OracleComp.IsCostBounded.pure won 0
  | r' + 1, log, st, won => by
    unfold saltedKeyWrapIntCtxtLoop
    refine ((hB (a, st)).bind (m := 2 + r' * (T + 2)) fun resp => ?_).mono
      (show T + (2 + r' * (T + 2)) = (r' + 1) * (T + 2) by ring).le
    cases resp with
    | inr _ => exact .pure won _
    | inl qry => cases qry with
      | wrap sk _ =>
        dsimp only
        split_ifs
        · exact (isQueryBounded_saltedKeyWrapIntCtxtLoop a wk hB r' log _ won).mono (by omega)
        · exact isQueryBounded_two_queries fun _ _ =>
            isQueryBounded_saltedKeyWrapIntCtxtLoop a wk hB r' _ _ won
      | unwrap _ _ =>
        exact isQueryBounded_two_queries fun _ _ =>
          isQueryBounded_saltedKeyWrapIntCtxtLoop a wk hB r' log _ _

/-- Query bound for `saltedKeyWrapIntCtxtExp`. -/
public theorem isQueryBounded_saltedKeyWrapIntCtxtExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {B : SaltedKeyWrapOnline Salt K State kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKeyWrapIntCtxtExp q B).IsQueryBounded (q * (T + 2)) := by
  unfold saltedKeyWrapIntCtxtExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun wk =>
      isQueryBounded_saltedKeyWrapIntCtxtLoop a wk hB q [] none false

private theorem isQueryBounded_saltedKeyWrapCcaRealLoop
    (a : Salt) (wk : K) {B : SaltedKeyWrapOnline Salt K State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (BitString kLen × WrappedKey kLen))
      (st : Option (State × SaltedKeyWrapReply kLen)),
      (saltedKeyWrapCcaRealLoop a wk B r log st).IsQueryBounded ((r + 1) * (T + 2))
  | 0, _, st => by
    unfold saltedKeyWrapCcaRealLoop
    exact ((hB (a, st)).bind (m := 2) fun resp => by cases resp <;> exact .pure _ 2).mono (by simp)
  | r' + 1, log, st => by
    unfold saltedKeyWrapCcaRealLoop
    refine ((hB (a, st)).bind (m := 2 + (r' + 1) * (T + 2)) fun resp => ?_).mono
      (show T + (2 + (r' + 1) * (T + 2)) = (r' + 2) * (T + 2) by ring).le
    cases resp with
    | inr b => exact .pure b _
    | inl qry => cases qry with
      | wrap _ _ =>
        dsimp only
        split_ifs
        · exact (isQueryBounded_saltedKeyWrapCcaRealLoop a wk hB r' log _).mono (by omega)
        · exact isQueryBounded_two_queries fun _ _ =>
            isQueryBounded_saltedKeyWrapCcaRealLoop a wk hB r' _ _
      | unwrap _ _ =>
        dsimp only
        split_ifs
        · exact (isQueryBounded_saltedKeyWrapCcaRealLoop a wk hB r' log _).mono (by omega)
        · exact isQueryBounded_two_queries fun _ _ =>
            isQueryBounded_saltedKeyWrapCcaRealLoop a wk hB r' log _

private theorem isQueryBounded_saltedKeyWrapCcaIdealLoop
    (a : Salt) {B : SaltedKeyWrapOnline Salt K State kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (skLog : List (BitString kLen)) (st : Option (State × SaltedKeyWrapReply kLen)),
      (saltedKeyWrapCcaIdealLoop a B r skLog st).IsQueryBounded ((r + 1) * (T + 2))
  | 0, _, st => by
    unfold saltedKeyWrapCcaIdealLoop
    exact ((hB (a, st)).bind (m := 2) fun resp => by cases resp <;> exact .pure _ 2).mono (by simp)
  | r' + 1, skLog, st => by
    unfold saltedKeyWrapCcaIdealLoop
    refine ((hB (a, st)).bind (m := 2 + (r' + 1) * (T + 2)) fun resp => ?_).mono
      (show T + (2 + (r' + 1) * (T + 2)) = (r' + 2) * (T + 2) by ring).le
    cases resp with
    | inr b => exact .pure b _
    | inl qry => cases qry with
      | wrap _ _ =>
        dsimp only
        split_ifs
        · exact (isQueryBounded_saltedKeyWrapCcaIdealLoop a hB r' skLog _).mono (by omega)
        · refine ((IsQueryBounded.sample ($ᵗ BitString kLen)).bind fun _ =>
            (IsQueryBounded.sample ($ᵗ BitString kLen)).bind fun _ =>
              isQueryBounded_saltedKeyWrapCcaIdealLoop a hB r' _ _).mono (by omega)
      | unwrap _ _ =>
        exact (isQueryBounded_saltedKeyWrapCcaIdealLoop a hB r' skLog _).mono (by omega)

/-- Query bound for `saltedKeyWrapCcaRealExp`. -/
public theorem isQueryBounded_saltedKeyWrapCcaRealExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {B : SaltedKeyWrapOnline Salt K State kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKeyWrapCcaRealExp q B).IsQueryBounded ((q + 1) * (T + 2)) := by
  unfold saltedKeyWrapCcaRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun wk =>
      isQueryBounded_saltedKeyWrapCcaRealLoop a wk hB q [] none

/-- Query bound for `saltedKeyWrapCcaIdealExp`. -/
public theorem isQueryBounded_saltedKeyWrapCcaIdealExp [Fintype Salt] [Nonempty Salt]
    {B : SaltedKeyWrapOnline Salt K State kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKeyWrapCcaIdealExp q B).IsQueryBounded ((q + 1) * (T + 2)) := by
  unfold saltedKeyWrapCcaIdealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_saltedKeyWrapCcaIdealLoop a hB q [] none

/-- `embedSaltedKeyWrapCpaOnline` preserves per-round query bounds. -/
public theorem isQueryBounded_embedSaltedKeyWrapCpaOnline
    {B : Salt × Option (State × Option (WrappedKey kLen)) →
      ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen)
        ((BitString kLen × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (embedSaltedKeyWrapCpaOnline B c).IsQueryBounded T := fun _ => by
  refine ((hB _).bind (m := 0) fun resp => ?_).mono (by omega)
  cases resp with
  | inl p => exact OracleComp.IsCostBounded.pure (Sum.inl (SaltedKeyWrapQuery.wrap p.1 p.2)) 0
  | inr b => exact OracleComp.IsCostBounded.pure (Sum.inr b) 0

end QueryBounds

end Cslib.Crypto.AIROM
