/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Scheme

/-!
# Salted Random-Oracle HIBE: Selective-ID IND-CPA Experiments, Games, and Query Bounds

Defines the adaptive `q`-extraction-query selective-ID (`sID-IND$-CPA` and left-vs-right
`sID-IND-CPA`) experiments and `AI-ROM` games for depth-`L` salted Gentry-Silverberg HIBE,
together with exact query bounds.

The adversary may freely interleave up to `q` adaptive secret-key extraction queries (for any
identity not a prefix of `idStar`, across depths `0 .. L`) both before and after a single
challenge encryption query on `idStar`. Because `eval_hibeDelegateChainComp_extract_eq` proves
exact `PMF` equality between delegated keys and root-extracted keys, answering non-prefix
extraction queries from `msk` is identically distributed to an arbitrary delegation oracle.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedHIBE.SaltedHibeReply`,
  `Cslib.Crypto.AIROM.SaltedHIBE.SaltedHibeChallenge`,
  `Cslib.Crypto.AIROM.SaltedHIBE.SaltedHibeQuery`,
  `Cslib.Crypto.AIROM.SaltedHIBE.SaltedHibeOnline`,
  `Cslib.Crypto.AIROM.SaltedHIBE.SaltedHibeAdversary`: selective-ID adversary interfaces.
* `Cslib.Crypto.AIROM.SaltedHIBE.hibeQueryExtList`,
  `Cslib.Crypto.AIROM.SaltedHIBE.hibeOracleExtract`,
  `Cslib.Crypto.AIROM.SaltedHIBE.hibeOracleChallenge`: oracle-backed HIBE extraction and
  challenge encryption routines.
* `Cslib.Crypto.AIROM.SaltedHIBE.hibePostLoop`, `Cslib.Crypto.AIROM.SaltedHIBE.hibePreLoop`,
  `Cslib.Crypto.AIROM.SaltedHIBE.hibeExpQueryBound`,
  `Cslib.Crypto.AIROM.SaltedHIBE.saltedHibeRealExp`,
  `Cslib.Crypto.AIROM.SaltedHIBE.saltedHibeRandExp`,
  `Cslib.Crypto.AIROM.SaltedHIBE.saltedHibeLRExp`: selective-ID IND-CPA experiments.
* `Cslib.Crypto.AIROM.SaltedHIBE.saltedHibeRealGame`,
  `Cslib.Crypto.AIROM.SaltedHIBE.saltedHibeRandGame`,
  `Cslib.Crypto.AIROM.SaltedHIBE.saltedHibeLRGame`: `AI-ROM` selective-ID games.

## Main results

* `Cslib.Crypto.AIROM.SaltedHIBE.isQueryBounded_saltedHibeRealExp`,
  `Cslib.Crypto.AIROM.SaltedHIBE.isQueryBounded_saltedHibeRandExp`,
  `Cslib.Crypto.AIROM.SaltedHIBE.isQueryBounded_saltedHibeLRExp`: experiment query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedHIBE

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Selective-ID Adversary Interface -/

/-- Reply delivered to an online HIBE adversary after a key-extraction or challenge query. -/
public inductive SaltedHibeReply (G₁ G₂ : Type) (mLen : ℕ) where
  /-- Result of an extraction query (`none` when forbidden). -/
  | extractKey (sk : Option (HibeSK G₁ G₂))
  /-- Challenge ciphertext returned for the target identity. -/
  | challengeCT (ct : HibeCT G₁ G₂ mLen)
  deriving DecidableEq

/-- Per-round input delivered to an online HIBE adversary: public salt `salt`, master public key
`mpk = msk * g1`, and optional `(state, reply)` from the previous oracle call. -/
public structure SaltedHibeChallenge (Salt G₁ G₂ State : Type) (mLen : ℕ) where
  /-- Public per-instance salt. -/
  salt : Salt
  /-- Master public key `msk * g1`. -/
  mpk : G₁
  /-- Saved adversary state and previous oracle reply (`none` on the first call). -/
  prev : Option (State × SaltedHibeReply G₁ G₂ mLen)

/-- Adaptive adversary action in the selective-ID salted HIBE IND-CPA game. -/
public inductive SaltedHibeQuery (L : ℕ) (Id State Req : Type) where
  /-- Request a secret key for `id` (answered iff `id` is not a prefix of `idStar`). -/
  | extract (id : HibeId L Id) (nextState : State)
  /-- Submit challenge request `req` for the target identity (allowed once). -/
  | challenge (req : Req) (nextState : State)
  /-- Halt with distinguishing bit `b`. -/
  | halt (b : Bool)

/-- Online adversary callback for selective-ID salted HIBE IND-CPA games. -/
public abbrev SaltedHibeOnline (L : ℕ) (Salt G₁ G₂ Gₜ Id State Req : Type) (mLen : ℕ) : Type :=
  SaltedHibeChallenge Salt G₁ G₂ State mLen →
    ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen)
      (SaltedHibeQuery L Id State Req)

/-- `(S, T)`-`AI-ROM` adversary type for selective-ID salted HIBE IND-CPA games. -/
public abbrev SaltedHibeAdversary (L : ℕ) (Salt G₁ G₂ Gₜ Id State Req : Type)
    (mLen S : ℕ) : Type :=
  AIROMAdversary (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) S
    (SaltedHibeChallenge Salt G₁ G₂ State mLen) (SaltedHibeQuery L Id State Req)

/-! ### Oracle-Backed Extraction, Challenge Encryption, Loops, and Games -/

/-- Query `H1` along a list of delegation components starting at level `lvl + 1`. -/
@[expose] public def hibeQueryExtList {L mLen : ℕ} {Salt Id G₂ Gₜ : Type}
    (a : Salt) : (lvl : ℕ) → (ext : List Id) → (lvl + ext.length ≤ L) →
    ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) (List G₂)
  | _, [], _ => pure []
  | lvl, x :: xs, hlen => do
    have hlt : lvl + 1 < L + 1 := by simp only [List.length_cons] at hlen; omega
    have hrest : (lvl + 1) + xs.length ≤ L := by simp only [List.length_cons] at hlen; omega
    let p ← ProbOracleComp.query (a, Sum.inl (⟨lvl + 1, hlt⟩, x))
    let rest ← hibeQueryExtList a (lvl + 1) xs hrest
    pure (p.1 :: rest)

/-- `hibeQueryExtList` makes exactly `ext.length` random-oracle queries. -/
private theorem isQueryBounded_hibeQueryExtList {L mLen : ℕ} {Salt Id G₂ Gₜ : Type}
    (a : Salt) :
    ∀ (lvl : ℕ) (ext : List Id) (hlen : lvl + ext.length ≤ L),
      (hibeQueryExtList (mLen := mLen) (G₂ := G₂) (Gₜ := Gₜ) a lvl ext hlen).IsQueryBounded
        ext.length
  | _, [], _ => .pure [] 0
  | lvl, x :: xs, hlen => by
    unfold hibeQueryExtList
    have hlt : lvl + 1 < L + 1 := by simp only [List.length_cons] at hlen; omega
    have hrest : (lvl + 1) + xs.length ≤ L := by simp only [List.length_cons] at hlen; omega
    refine ((IsQueryBounded.query (a, Sum.inl (⟨lvl + 1, hlt⟩, x))).bind (m := xs.length) fun _ =>
      ((isQueryBounded_hibeQueryExtList a (lvl + 1) xs hrest).bind (m := 0) fun _ =>
        .pure _ 0).mono (Nat.add_zero _).le).mono ?_
    rw [List.length_cons]
    omega

/-- Evaluating `hibeQueryExtList` against a deterministic oracle `H` returns the list of `H1`
points along `ext`. -/
public theorem eval_hibeQueryExtList_run {L mLen : ℕ} {Salt Id G₂ Gₜ : Type}
    (H : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen) (a : Salt) :
    ∀ (lvl : ℕ) (ext : List Id) (hlen : lvl + ext.length ≤ L),
      ProbComp.eval ((hibeQueryExtList a lvl ext hlen).run fun d => pure (H d)) =
        PMF.pure (List.ofFn fun j : Fin ext.length =>
          hibeHash1 H (a, (⟨lvl + j.val + 1, by have := j.isLt; omega⟩, ext[j])))
  | _, [], _ => by simp [hibeQueryExtList]
  | lvl, x :: xs, hlen => by
    have hrest : (lvl + 1) + xs.length ≤ L := by simp only [List.length_cons] at hlen; omega
    simp only [hibeQueryExtList, run_bind, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, eval_hibeQueryExtList_run H a (lvl + 1) xs hrest, PMF.pure_bind]
    congr 1
    rw [List.ofFn_succ]
    congr 1
    refine congrArg List.ofFn (funext fun j => ?_)
    exact congrArg (fun k => (H (a, Sum.inl (k, xs[j]))).1)
      (Fin.ext (by simp only [Fin.val_succ]; omega))

section OracleHelpers

variable {L mLen : ℕ} {F G₁ G₂ Gₜ Salt Id State Req : Type}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]

/-- Oracle-backed secret-key extraction for `id`: queries `H1` at levels `0 .. id.path.length` and
samples uniform delegation scalars `ts : Fin id.path.length -> F`. -/
@[expose] public noncomputable def hibeOracleExtract [Fintype F] (g₁ : G₁) (a : Salt) (msk : F)
    (id : HibeId L Id) :
    ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen)
      (HibeSK G₁ G₂) := do
  let p0 ← ProbOracleComp.query (a, Sum.inl (⟨0, Nat.zero_lt_succ L⟩, id.root))
  let ps ← hibeQueryExtList a 0 id.path (by simpa using id.depth_le)
  let ts ← ProbOracleComp.sample ($ᵗ (Fin id.path.length → F))
  pure ⟨msk • p0.1 + (List.zipWith (fun t p => t • p) (List.ofFn ts) ps).sum,
    List.ofFn fun j => ts j • g₁⟩

/-- `hibeOracleExtract` makes at most `L + 1` random-oracle queries. -/
private theorem isQueryBounded_hibeOracleExtract [Fintype F] (g₁ : G₁) (a : Salt) (msk : F)
    (id : HibeId L Id) :
    (hibeOracleExtract (mLen := mLen) (G₂ := G₂) (Gₜ := Gₜ) g₁ a msk id).IsQueryBounded
      (L + 1) := by
  unfold hibeOracleExtract
  have hle : 1 + id.path.length ≤ L + 1 := by have := id.depth_le; omega
  refine ((IsQueryBounded.query (a, Sum.inl (⟨0, Nat.zero_lt_succ L⟩, id.root))).bind
    (m := id.path.length) fun _ =>
    ((isQueryBounded_hibeQueryExtList a 0 id.path (by simpa using id.depth_le)).bind (m := 0)
      fun _ =>
      ((IsQueryBounded.sample ($ᵗ (Fin id.path.length → F))).bind (m := 0) fun _ =>
        .pure _ 0).mono (Nat.zero_add 0).le).mono (Nat.add_zero _).le).mono hle

/-- Post-challenge adaptive key-extraction loop for selective-ID salted HIBE (`rem` remaining
extraction queries; rejects any prefix of `idStar` and any second challenge). -/
@[expose] public noncomputable def hibePostLoop [Fintype F] [DecidableEq Id] (g₁ : G₁)
    (idStar : HibeId L Id) (a : Salt) (msk : F)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    ℕ → Option (State × SaltedHibeReply G₁ G₂ mLen) →
      ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) Bool
  | 0, prev => do
    match ← B ⟨a, msk • g₁, prev⟩ with
    | .halt b => pure b
    | .extract _ _ => pure false
    | .challenge _ _ => pure false
  | rem + 1, prev => do
    match ← B ⟨a, msk • g₁, prev⟩ with
    | .halt b => pure b
    | .challenge _ _ => pure false
    | .extract id st' =>
      if id.isPrefixOf idStar then
        hibePostLoop g₁ idStar a msk B rem (some (st', .extractKey none))
      else
        let sk ← hibeOracleExtract g₁ a msk id
        hibePostLoop g₁ idStar a msk B rem (some (st', .extractKey (some sk)))

/-- Query bound for a single post-challenge or pre-challenge guarded extraction step. -/
public theorem isQueryBounded_hibeExtractStep [Fintype F] {rem T : ℕ} (g₁ : G₁) (a : Salt) (msk : F)
    (id : HibeId L Id) (cond : Bool)
    {kNone : ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) Bool}
    {kSome : HibeSK G₁ G₂ →
      ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) Bool}
    (hNone : kNone.IsQueryBounded ((rem + 1) * T + rem * (L + 1)))
    (hSome : ∀ sk, (kSome sk).IsQueryBounded ((rem + 1) * T + rem * (L + 1))) :
    (if cond then kNone else hibeOracleExtract g₁ a msk id >>= kSome).IsQueryBounded
      ((rem + 1) * T + (rem + 1) * (L + 1)) := by
  split_ifs
  · exact hNone.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)
  · exact ((isQueryBounded_hibeOracleExtract g₁ a msk id).bind hSome).mono (by
      have : (L + 1) + ((rem + 1) * T + rem * (L + 1)) =
          (rem + 1) * T + (rem + 1) * (L + 1) := by ring
      exact this.le)

private theorem isQueryBounded_hibePostLoop [Fintype F] [DecidableEq Id] {T : ℕ} (g₁ : G₁)
    (idStar : HibeId L Id) (a : Salt) (msk : F)
    {B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (prev : Option (State × SaltedHibeReply G₁ G₂ mLen)),
      (hibePostLoop g₁ idStar a msk B rem prev).IsQueryBounded
        ((rem + 1) * T + rem * (L + 1))
  | 0, prev =>
    ((hB _).bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (by simp)
  | rem + 1, prev =>
    ((hB _).bind (m := (rem + 1) * T + (rem + 1) * (L + 1)) fun resp => by
      cases resp with
      | halt b => exact .pure b _
      | challenge _ _ => exact .pure false _
      | extract id st' =>
        exact isQueryBounded_hibeExtractStep g₁ a msk id (id.isPrefixOf idStar)
          (isQueryBounded_hibePostLoop g₁ idStar a msk hB rem _)
          (fun _ => isQueryBounded_hibePostLoop g₁ idStar a msk hB rem _)).mono (by
      have : T + ((rem + 1) * T + (rem + 1) * (L + 1)) =
          (rem + 1 + 1) * T + (rem + 1) * (L + 1) := by ring
      exact this.le)

variable [AddCommGroup Gₜ] [Module F Gₜ]

/-- Oracle-backed challenge encryption on `idStar`: when `sel? = some sel`, masks `sel req` with
`H2(a, r * pair (msk * g1) P0)`; when `sel? = none`, samples a uniform pad in `BitString mLen`. -/
@[expose] public noncomputable def hibeOracleChallenge (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (sel? : Option (Req → BitString mLen)) (a : Salt) (msk r : F) (idStar : HibeId L Id)
    (req : Req) :
    ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen)
      (HibeCT G₁ G₂ mLen) := do
  let p0 ← ProbOracleComp.query (a, Sum.inl (⟨0, Nat.zero_lt_succ L⟩, idStar.root))
  let ps ← hibeQueryExtList a 0 idStar.path (by simpa using idStar.depth_le)
  match sel? with
  | some sel =>
    let pad ← ProbOracleComp.query (a, Sum.inr (r • pair (msk • g₁) p0.1))
    pure ⟨r • g₁, ps.map (r • ·), sel req + pad.2⟩
  | none =>
    let vRand ← ProbOracleComp.sample ($ᵗ BitString mLen)
    pure ⟨r • g₁, ps.map (r • ·), vRand⟩

/-- `hibeOracleChallenge` makes at most `L + 2` queries in real mode and `L + 1` in random mode. -/
private theorem isQueryBounded_hibeOracleChallenge (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (sel? : Option (Req → BitString mLen)) (a : Salt) (msk r : F) (idStar : HibeId L Id)
    (req : Req) :
    (hibeOracleChallenge pair g₁ sel? a msk r idStar req).IsQueryBounded
      (L + 1 + if sel?.isSome then 1 else 0) := by
  unfold hibeOracleChallenge
  have htail (p0 : SaltedHibeRange G₂ mLen) :
      ProbOracleComp.IsQueryBounded (do
        let ps : List G₂ ← hibeQueryExtList (mLen := mLen) (Gₜ := Gₜ) a 0 idStar.path
          (by simpa using idStar.depth_le)
        match sel? with
        | some sel =>
          let pad ← ProbOracleComp.query (a, Sum.inr (r • pair (msk • g₁) p0.1))
          pure (HibeCT.mk (r • g₁) (ps.map (r • ·)) (sel req + pad.2))
        | none =>
          let vRand ← ProbOracleComp.sample ($ᵗ BitString mLen)
          pure (HibeCT.mk (r • g₁) (ps.map (r • ·)) vRand))
        (idStar.path.length + if sel?.isSome then 1 else 0) := by
    refine (isQueryBounded_hibeQueryExtList a 0 idStar.path (by simpa using idStar.depth_le)).bind
      (m := if sel?.isSome then 1 else 0) fun ps => ?_
    cases sel? with
    | some sel =>
      exact ((IsQueryBounded.query (a, Sum.inr (r • pair (msk • g₁) p0.1))).bind (m := 0) fun _ =>
        .pure _ 0).mono (by simp)
    | none =>
      exact ((IsQueryBounded.sample ($ᵗ BitString mLen)).bind (m := 0) fun _ =>
        .pure _ 0).mono (by simp)
  refine ((IsQueryBounded.query
    ((a, Sum.inl ((⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)), idStar.root)) :
      SaltedHibeDomain L Salt Id Gₜ)).bind htail).mono ?_
  have := idStar.depth_le
  omega

variable [Fintype F]

/-- Pre-challenge adaptive key-extraction loop for selective-ID salted HIBE (`rem` remaining
extraction queries, transitioning into `hibePostLoop` upon a single `.challenge` request). -/
@[expose] public noncomputable def hibePreLoop [DecidableEq Id]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (sel? : Option (Req → BitString mLen))
    (idStar : HibeId L Id) (a : Salt) (msk r : F)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    ℕ → Option (State × SaltedHibeReply G₁ G₂ mLen) →
      ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) Bool
  | 0, prev => do
    match ← B ⟨a, msk • g₁, prev⟩ with
    | .halt b => pure b
    | .extract _ _ => pure false
    | .challenge req st' =>
      let ct ← hibeOracleChallenge pair g₁ sel? a msk r idStar req
      hibePostLoop g₁ idStar a msk B 0 (some (st', .challengeCT ct))
  | rem + 1, prev => do
    match ← B ⟨a, msk • g₁, prev⟩ with
    | .halt b => pure b
    | .extract id st' =>
      if id.isPrefixOf idStar then
        hibePreLoop pair g₁ sel? idStar a msk r B rem (some (st', .extractKey none))
      else
        let sk ← hibeOracleExtract g₁ a msk id
        hibePreLoop pair g₁ sel? idStar a msk r B rem (some (st', .extractKey (some sk)))
    | .challenge req st' =>
      let ct ← hibeOracleChallenge pair g₁ sel? a msk r idStar req
      hibePostLoop g₁ idStar a msk B (rem + 1) (some (st', .challengeCT ct))

/-- Total experiment random-oracle query budget `(q + 2) * T + (q + 1) * (L + 1) + 1`. -/
@[expose] public def hibeExpQueryBound (L q T : ℕ) : ℕ :=
  (q + 2) * T + (q + 1) * (L + 1) + 1

omit [Fintype F] in
/-- Query bound for the challenge step followed by a `rem`-round post-challenge loop. -/
public theorem isQueryBounded_hibeChallengeStep {rem T : ℕ} (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (g₁ : G₁) (sel? : Option (Req → BitString mLen)) (a : Salt) (msk r : F) (target : HibeId L Id)
    (req : Req)
    {k : HibeCT G₁ G₂ mLen →
      ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) Bool}
    (hk : ∀ ct, (k ct).IsQueryBounded ((rem + 1) * T + rem * (L + 1))) :
    (hibeOracleChallenge pair g₁ sel? a msk r target req >>= k).IsQueryBounded
      ((rem + 1) * T + (rem + 1) * (L + 1) + 1) := by
  have hch : (hibeOracleChallenge pair g₁ sel? a msk r target req).IsQueryBounded (L + 2) :=
    (isQueryBounded_hibeOracleChallenge pair g₁ sel? a msk r target req).mono (by
      cases sel? <;> simp)
  exact (hch.bind hk).mono (by
    have : (L + 2) + ((rem + 1) * T + rem * (L + 1)) =
        (rem + 1) * T + (rem + 1) * (L + 1) + 1 := by ring
    exact this.le)

omit [AddCommGroup Gₜ] [Module F Gₜ] in
/-- Query bound for a pre-challenge extraction step followed by a `rem`-round pre-challenge loop. -/
public theorem isQueryBounded_hibePreExtractStep {rem T : ℕ} (g₁ : G₁) (a : Salt) (msk : F)
    (id : HibeId L Id)
    {k : HibeSK G₁ G₂ →
      ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) Bool}
    (hk : ∀ sk, (k sk).IsQueryBounded (hibeExpQueryBound L rem T)) :
    (hibeOracleExtract g₁ a msk id >>= k).IsQueryBounded
      ((rem + 2) * T + (rem + 2) * (L + 1) + 1) :=
  ((isQueryBounded_hibeOracleExtract g₁ a msk id).bind hk).mono (by
    have : (L + 1) + hibeExpQueryBound L rem T = (rem + 2) * T + (rem + 2) * (L + 1) + 1 := by
      unfold hibeExpQueryBound
      ring
    exact this.le)

private theorem isQueryBounded_hibePreLoop [DecidableEq Id] {T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (sel? : Option (Req → BitString mLen))
    (idStar : HibeId L Id) (a : Salt) (msk r : F)
    {B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (prev : Option (State × SaltedHibeReply G₁ G₂ mLen)),
      (hibePreLoop pair g₁ sel? idStar a msk r B rem prev).IsQueryBounded
        (hibeExpQueryBound L rem T)
  | 0, prev =>
    ((hB _).bind (m := T + (L + 1) + 1) fun resp => by
      cases resp with
      | halt b => exact .pure b _
      | extract _ _ => exact .pure false _
      | challenge req st' =>
        simpa only [zero_add, one_mul, zero_mul] using
          isQueryBounded_hibeChallengeStep (rem := 0) (T := T) pair g₁ sel? a msk r idStar req
            (fun _ => isQueryBounded_hibePostLoop g₁ idStar a msk hB 0 _)).mono (by
      have : T + (T + (L + 1) + 1) = hibeExpQueryBound L 0 T := by
        unfold hibeExpQueryBound
        ring
      exact this.le)
  | rem + 1, prev =>
    ((hB _).bind (m := (rem + 2) * T + (rem + 2) * (L + 1) + 1) fun resp => by
      cases resp with
      | halt b => exact .pure b _
      | extract id st' =>
        dsimp only
        split_ifs
        · exact (isQueryBounded_hibePreLoop pair g₁ sel? idStar a msk r hB rem _).mono (by
            unfold hibeExpQueryBound
            nlinarith)
        · exact isQueryBounded_hibePreExtractStep g₁ a msk id fun _ =>
            isQueryBounded_hibePreLoop pair g₁ sel? idStar a msk r hB rem _
      | challenge req st' =>
        exact isQueryBounded_hibeChallengeStep (rem := rem + 1) (T := T) pair g₁ sel? a msk r
          idStar req fun _ => isQueryBounded_hibePostLoop g₁ idStar a msk hB (rem + 1) _).mono (by
      have : T + ((rem + 2) * T + (rem + 2) * (L + 1) + 1) = hibeExpQueryBound L (rem + 1) T := by
        unfold hibeExpQueryBound
        ring
      exact this.le)

variable [Fintype Salt] [Nonempty Salt] [DecidableEq Id]

/-- Selective-ID real `IND$-CPA` experiment with message selector `sel` and `q` adaptive
key-extraction queries. -/
@[expose] public noncomputable def saltedHibeRealExp (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (sel : Req → BitString mLen) (idStar : HibeId L Id) (q : ℕ)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let msk ← ProbOracleComp.sample ($ᵗ F)
  let r ← ProbOracleComp.sample ($ᵗ F)
  hibePreLoop pair g₁ (some sel) idStar a msk r B q none

/-- Selective-ID ideal random-pad `IND$-CPA` experiment with `q` adaptive extraction queries. -/
@[expose] public noncomputable def saltedHibeRandExp (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (idStar : HibeId L Id) (q : ℕ)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let msk ← ProbOracleComp.sample ($ᵗ F)
  let r ← ProbOracleComp.sample ($ᵗ F)
  hibePreLoop pair g₁ none idStar a msk r B q none

/-- Selective-ID left-vs-right `IND-CPA` experiment (`false` left, `true` right). -/
@[expose] public noncomputable def saltedHibeLRExp (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (side : Bool) (idStar : HibeId L Id) (q : ℕ)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State (BitString mLen × BitString mLen) mLen) :
    ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) Bool :=
  saltedHibeRealExp pair g₁ (fun p => if side then p.2 else p.1) idStar q B

/-- `saltedHibeRealExp` lifts a per-round `T`-query adversary to `hibeExpQueryBound L q T`. -/
public theorem isQueryBounded_saltedHibeRealExp {q T : ℕ} (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (sel : Req → BitString mLen) (idStar : HibeId L Id)
    {B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHibeRealExp pair g₁ sel idStar q B).IsQueryBounded (hibeExpQueryBound L q T) := by
  unfold saltedHibeRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ F)).bind fun msk =>
      (IsQueryBounded.sample ($ᵗ F)).bind fun r =>
        isQueryBounded_hibePreLoop pair g₁ (some sel) idStar a msk r hB q none

/-- `saltedHibeRandExp` lifts a per-round `T`-query adversary to `hibeExpQueryBound L q T`. -/
public theorem isQueryBounded_saltedHibeRandExp {q T : ℕ} (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (idStar : HibeId L Id)
    {B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHibeRandExp pair g₁ idStar q B).IsQueryBounded (hibeExpQueryBound L q T) := by
  unfold saltedHibeRandExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ F)).bind fun msk =>
      (IsQueryBounded.sample ($ᵗ F)).bind fun r =>
        isQueryBounded_hibePreLoop pair g₁ none idStar a msk r hB q none

/-- `saltedHibeLRExp` lifts a per-round `T`-query adversary to `hibeExpQueryBound L q T`. -/
public theorem isQueryBounded_saltedHibeLRExp {q T : ℕ} (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (side : Bool) (idStar : HibeId L Id)
    {B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State (BitString mLen × BitString mLen) mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHibeLRExp pair g₁ side idStar q B).IsQueryBounded (hibeExpQueryBound L q T) :=
  isQueryBounded_saltedHibeRealExp pair g₁
    (fun p : BitString mLen × BitString mLen => if side then p.2 else p.1) idStar hB

section Games

variable [DecidableEq Salt] [Fintype Id] [Fintype G₂] [Fintype Gₜ] [DecidableEq Gₜ]

/-- The `AI-ROM` selective-ID real `IND$-CPA` game for salted HIBE. -/
@[expose] public noncomputable def saltedHibeRealGame {S : ℕ} (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (g₁ : G₁) (idStar : HibeId L Id) (q : ℕ)
    (A : SaltedHibeAdversary L Salt G₁ G₂ Gₜ Id State (BitString mLen) mLen S) : Game :=
  airomGame (saltedHibeRealExp pair g₁ id idStar q) A

/-- The `AI-ROM` selective-ID ideal random-pad `IND$-CPA` game for salted HIBE. -/
@[expose] public noncomputable def saltedHibeRandGame {S : ℕ} (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (g₁ : G₁) (idStar : HibeId L Id) (q : ℕ)
    (A : SaltedHibeAdversary L Salt G₁ G₂ Gₜ Id State (BitString mLen) mLen S) : Game :=
  airomGame (saltedHibeRandExp pair g₁ idStar q) A

/-- The `AI-ROM` selective-ID left-vs-right `IND-CPA` game (`false` left, `true` right). -/
@[expose] public noncomputable def saltedHibeLRGame {S : ℕ} (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (g₁ : G₁) (side : Bool) (idStar : HibeId L Id) (q : ℕ)
    (A : SaltedHibeAdversary L Salt G₁ G₂ Gₜ Id State (BitString mLen × BitString mLen) mLen S) :
    Game :=
  airomGame (saltedHibeLRExp pair g₁ side idStar q) A

end Games

end OracleHelpers

end Cslib.Crypto.AIROM.SaltedHIBE
