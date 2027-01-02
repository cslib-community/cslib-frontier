/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Ring

/-!
# Salted Random-Oracle Multi-Message Aggregate Signatures: Definitions and Target Games

Core domain types, signing, list/incremental/multiset aggregation, pairing verification, adaptive
aggregate `EUF-CMA` and key-only `EUF-KOA` experiments/games, query-count bounds, and trapdoor-free
Bellare-Rogaway co-CDH target games for Boneh-Gentry-Lynn-Shacham (`BGLS`) salted random-oracle
multi-message aggregate signatures over a scalar ring/field `F` and bilinear pairing
`pair : G0 ->_l[F] G1 ->_l[F] Gt`.

Each individual signature on message `m` under secret key `sk : F` (public key `pk = sk * g1`) and
public salt `a : Salt` is `sk * H (a, (pk, m))` in `G0`, using `(pk, m)` domain separation together
with distinct-entry verification (`items.Nodup`) to prevent rogue-key and duplicate-entry attacks.

**Scope note (tracked in #25914):** `saltedAggCDHGame` and `saltedAggKoaCDHGame` carry no adversary
efficiency class or reduction efficiency certificate, so bounding them directly is an intermediate
reduction step rather than a standalone computational co-CDH assumption.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedAggregateSig.SaltedAggEntry`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.SaltedAggSig`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.SaltedAggChallenge`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.SaltedAggKoaChallenge`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.SaltedAggQuery`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.SaltedAggOnline`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.SaltedAggAdversary`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.SaltedAggKoaOnline`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.SaltedAggKoaAdversary`: domain records and adversary
  interfaces.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggSign`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggCombine`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggCombineTwo`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggCombineMultiset`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggVerify`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggVerifyMultiset`: signing, list/incremental/
  multiset aggregation, and aggregate pairing verification.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggKoaToCma`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggQueryList`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggFindTarget`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggLoop`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggExp`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggGame`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggKoaExp`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggKoaGame`: adaptive `q`-signing-query aggregate
  `EUF-CMA` and key-only `EUF-KOA` experiments and `AI-ROM` games with max aggregate size `maxAgg`.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggPlantOracle`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggPeel`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggSimLoop`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggCDHGame`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggKoaCDHGame`: trapdoor-free Bellare-Rogaway
  aggregate co-CDH simulation games receiving only `(pk0, pk1, y) = (sk * g0, sk * g1, y)`.

## Main results

* `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggFindTarget_isSome_iff`: freshness selection
  characterization.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.isQueryBounded_saltedAggKoaToCma`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.isQueryBounded_saltedAggExp`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.isQueryBounded_saltedAggKoaExp`: experiment query bounds.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggExp_eq_false_of_zero_or_empty`: vacuous
  zero-aggregate and empty-message experiment collapse.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.succProbability_saltedAggCDHGame_const`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.succProbability_saltedAggKoaCDHGame_const`: trapdoor-free
  constant-adversary sanity checks (`1 / |G0|`).
-/

namespace Cslib.Crypto.AIROM.SaltedAggregateSig

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH

/-! ### Domain Records and Adversary Interfaces -/

/-- A public-key/message entry `(pk, msg)` signed in an aggregate signature. -/
public structure SaltedAggEntry (G₁ M : Type) where
  /-- Signer public key in `G1`. -/
  pk : G₁
  /-- Message signed under `pk`. -/
  msg : M
  deriving DecidableEq

/-- `Fintype` instance for `SaltedAggEntry G1 M` transported from `G1 x M`. -/
public instance instFintypeSaltedAggEntry {G₁ M : Type} [Fintype G₁] [Fintype M] :
    Fintype (SaltedAggEntry G₁ M) :=
  Fintype.ofEquiv (G₁ × M)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun e => (e.pk, e.msg)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A salted aggregate signature carrying public salt `salt` and aggregate group element `elem`. -/
public structure SaltedAggSig (Salt G₀ : Type) where
  /-- Public salt bound to the aggregate signature. -/
  salt : Salt
  /-- Aggregate signature element `sum_i sk_i * H (salt, (pk_i, m_i))` in `G0`. -/
  elem : G₀
  deriving DecidableEq

/-- Per-round input delivered to an adaptive aggregate `EUF-CMA` adversary: honest target public
key `pk`, public salt `salt`, and optional previous `(state, signatureElem)` reply. -/
public structure SaltedAggChallenge (G₁ Salt G₀ State : Type) where
  /-- Honest challenge signer's public key `sk * g1` in `G1`. -/
  pk : G₁
  /-- Public per-session salt. -/
  salt : Salt
  /-- Adversary state and honest signature element returned from the previous query, if any. -/
  reply : Option (State × G₀)

/-- Input delivered to a key-only (`EUF-KOA`, zero signing queries) aggregate adversary. -/
public structure SaltedAggKoaChallenge (G₁ Salt : Type) where
  /-- Honest challenge signer's public key `sk * g1` in `G1`. -/
  pk : G₁
  /-- Public per-session salt. -/
  salt : Salt

/-- Adaptive aggregate `EUF-CMA` adversary action: either request the honest signer's individual
signature on `msg` carrying `nextState`, or submit a candidate aggregate forgery `(items, sig)`. -/
public inductive SaltedAggQuery (G₁ M Salt G₀ State : Type) where
  /-- Request the honest signer's individual signature on `msg`, passing `nextState`. -/
  | sign (msg : M) (nextState : State)
  /-- Submit a candidate aggregate forgery `(items, sig)`. -/
  | forge (items : List (SaltedAggEntry G₁ M)) (sig : SaltedAggSig Salt G₀)

/-- Online adaptive aggregate `EUF-CMA` adversary callback. -/
public abbrev SaltedAggOnline (G₁ Salt M G₀ State : Type) : Type :=
  SaltedAggChallenge G₁ Salt G₀ State →
    ProbOracleComp (fun _ : Salt × SaltedAggEntry G₁ M => G₀) (SaltedAggQuery G₁ M Salt G₀ State)

/-- `(S, T)`-`AI-ROM` adaptive aggregate `EUF-CMA` adversary. -/
public abbrev SaltedAggAdversary (G₁ Salt M G₀ State : Type) (S : ℕ) : Type :=
  AIROMAdversary (Salt × SaltedAggEntry G₁ M) G₀ S (SaltedAggChallenge G₁ Salt G₀ State)
    (SaltedAggQuery G₁ M Salt G₀ State)

/-- Online key-only (`EUF-KOA`) aggregate adversary callback. -/
public abbrev SaltedAggKoaOnline (G₁ Salt M G₀ : Type) : Type :=
  SaltedAggKoaChallenge G₁ Salt →
    ProbOracleComp (fun _ : Salt × SaltedAggEntry G₁ M => G₀)
      (List (SaltedAggEntry G₁ M) × SaltedAggSig Salt G₀)

/-- `(S, T)`-`AI-ROM` key-only (`EUF-KOA`) aggregate adversary. -/
public abbrev SaltedAggKoaAdversary (G₁ Salt M G₀ : Type) (S : ℕ) : Type :=
  AIROMAdversary (Salt × SaltedAggEntry G₁ M) G₀ S (SaltedAggKoaChallenge G₁ Salt)
    (List (SaltedAggEntry G₁ M) × SaltedAggSig Salt G₀)

/-! ### Scheme Algorithms -/

section Scheme

/-- Incremental two-signature re-aggregation combining two individual or aggregate signatures. -/
@[expose] public def saltedAggCombineTwo {G₀ Salt : Type} [Add G₀]
    (s₁ s₂ : SaltedAggSig Salt G₀) : SaltedAggSig Salt G₀ :=
  ⟨s₁.salt, s₁.elem + s₂.elem⟩

variable {F G₀ G₁ Gₜ Salt M : Type}
  [CommSemiring F]
  [AddCommMonoid G₀] [Module F G₀]
  [AddCommMonoid G₁] [Module F G₁]
  [AddCommMonoid Gₜ] [Module F Gₜ]

/-- Individual salted BGLS signing under secret key `sk` (public key `sk * g1`), public salt `a`,
and message `m`: outputs `(a, sk * H (a, (sk * g1, m)))`. -/
@[expose] public def saltedAggSign (g₁ : G₁) (H : Salt × SaltedAggEntry G₁ M → G₀)
    (sk : F) (a : Salt) (m : M) : SaltedAggSig Salt G₀ :=
  ⟨a, sk • H (a, ⟨sk • g₁, m⟩)⟩

/-- List aggregation of individual or already-aggregated signatures under public salt `a`. -/
@[expose] public def saltedAggCombine (a : Salt) (sigs : List (SaltedAggSig Salt G₀)) :
    SaltedAggSig Salt G₀ :=
  ⟨a, (sigs.map SaltedAggSig.elem).sum⟩

/-- Multiset aggregation of individual or already-aggregated signatures under public salt `a`. -/
@[expose] public def saltedAggCombineMultiset (a : Salt)
    (sigs : Multiset (SaltedAggSig Salt G₀)) : SaltedAggSig Salt G₀ :=
  ⟨a, (sigs.map SaltedAggSig.elem).sum⟩

/-- Aggregate pairing verification for a list of `(pk, msg)` entries under public salt `a`: accepts
iff `items` has pairwise distinct `(pk, msg)` entries, `sig.salt = a`, and
`pair sig.elem g1 = sum_{e in items} pair (H (a, e)) e.pk`. -/
@[expose] public def saltedAggVerify [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq Gₜ] (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : Salt × SaltedAggEntry G₁ M → G₀) (a : Salt)
    (items : List (SaltedAggEntry G₁ M)) (sig : SaltedAggSig Salt G₀) : Bool :=
  decide (items.Nodup ∧ sig.salt = a ∧
    pair sig.elem g₁ = (items.map fun e => pair (H (a, e)) e.pk).sum)

/-- Multiset aggregate pairing verification under public salt `a`. -/
@[expose] public noncomputable def saltedAggVerifyMultiset (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ)
    (g₁ : G₁) (H : Salt × SaltedAggEntry G₁ M → G₀) (a : Salt)
    (items : Multiset (SaltedAggEntry G₁ M)) (sig : SaltedAggSig Salt G₀) : Bool :=
  open scoped Classical in
  decide (items.Nodup ∧ sig.salt = a ∧
    pair sig.elem g₁ = (items.map fun e => pair (H (a, e)) e.pk).sum)

end Scheme

/-! ### Oracle Query Helpers -/

section QueryHelpers

variable {G₀ G₁ Salt M : Type}

/-- Embed a key-only (`EUF-KOA`) online adversary into an adaptive (`EUF-CMA`) online adversary
that immediately outputs a single forge query. -/
@[expose] public def saltedAggKoaToCma (B : SaltedAggKoaOnline G₁ Salt M G₀) :
    SaltedAggOnline G₁ Salt M G₀ Unit := fun c =>
  B ⟨c.pk, c.salt⟩ >>= fun (items, sig) => pure (.forge items sig)

/-- `saltedAggKoaToCma` preserves the exact per-round query bound `T`. -/
public theorem isQueryBounded_saltedAggKoaToCma {T : ℕ} {B : SaltedAggKoaOnline G₁ Salt M G₀}
    (hB : ∀ c, (B c).IsQueryBounded T) (c : SaltedAggChallenge G₁ Salt G₀ Unit) :
    (saltedAggKoaToCma B c).IsQueryBounded T :=
  ((hB ⟨c.pk, c.salt⟩).bind (m := 0) fun _ => .pure _ 0).mono (Nat.add_zero T).le

/-- Query the random oracle at `(a, e)` for every entry `e` in `items`, returning the paired
entry-digest list. -/
@[expose] public def saltedAggQueryList (a : Salt) :
    List (SaltedAggEntry G₁ M) →
      ProbOracleComp (fun _ : Salt × SaltedAggEntry G₁ M => G₀) (List (SaltedAggEntry G₁ M × G₀))
  | [] => pure []
  | e :: rest => do
    let h ← ProbOracleComp.query (a, e)
    let hs ← saltedAggQueryList a rest
    return (e, h) :: hs

/-- Select the first entry in `items` belonging to challenge public key `pk1` whose message is not
in the signing log `log`. -/
@[expose] public def saltedAggFindTarget [DecidableEq G₁] [DecidableEq M]
    (pk₁ : G₁) (log : List M) (items : List (SaltedAggEntry G₁ M)) : Option M :=
  (items.find? fun e => decide (e.pk = pk₁ ∧ e.msg ∉ log)).map SaltedAggEntry.msg

/-- `saltedAggFindTarget pk1 log items` succeeds iff `items` contains a fresh `(pk1, msg)` entry
with `msg not in log`. -/
public theorem saltedAggFindTarget_isSome_iff [DecidableEq G₁] [DecidableEq M]
    (pk₁ : G₁) (log : List M) (items : List (SaltedAggEntry G₁ M)) :
    (saltedAggFindTarget pk₁ log items).isSome ↔ ∃ e ∈ items, e.pk = pk₁ ∧ e.msg ∉ log := by
  simp [saltedAggFindTarget, List.find?_isSome]

private theorem isQueryBounded_saltedAggQueryList (a : Salt) :
    ∀ items : List (SaltedAggEntry G₁ M),
      (saltedAggQueryList (G₀ := G₀) a items).IsQueryBounded items.length
  | [] => .pure _ 0
  | e :: rest => by
    unfold saltedAggQueryList
    refine ((IsQueryBounded.query (a, e)).bind fun _ =>
      (isQueryBounded_saltedAggQueryList a rest).bind fun _ => .pure _ 0).mono ?_
    simp [Nat.add_comm]

end QueryHelpers

/-! ### Adaptive Aggregate `EUF-CMA` and `EUF-KOA` Experiments and Games -/

section Experiments

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [CommSemiring F]
  [AddCommMonoid G₀] [Module F G₀]
  [AddCommMonoid G₁] [Module F G₁]
  [AddCommMonoid Gₜ] [Module F Gₜ]

/-- Adaptive `r`-signing-query aggregate `EUF-CMA` loop for challenge signer `sk` (public key
`pk1 = sk * g1`), public salt `a`, and max aggregate size `maxAgg`. Honest signing queries
`.sign m st'` return `sk * H (a, (pk1, m))` and prepend `m` to `log`; a forgery `.forge items sig`
wins iff `items.length <= maxAgg`, `items.Nodup`, `sig.salt = a`, `items` contains an unqueried
entry `(pk1, m)` with `m not in log`, and `pair sig.elem g1 = sum_{e in items} pair (H (a, e))
e.pk`. -/
@[expose] public noncomputable def saltedAggLoop [DecidableEq Salt] [DecidableEq G₁]
    [DecidableEq M] [DecidableEq Gₜ] (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (maxAgg : ℕ)
    (sk : F) (a : Salt) (B : SaltedAggOnline G₁ Salt M G₀ State) :
    ℕ → List M → Option (State × G₀) →
      ProbOracleComp (fun _ : Salt × SaltedAggEntry G₁ M => G₀) Bool
  | rem, log, st => do
    let pk₁ := sk • g₁
    match ← B ⟨pk₁, a, st⟩ with
    | .forge items sig =>
      if items.length ≤ maxAgg ∧ items.Nodup ∧ sig.salt = a ∧
          (saltedAggFindTarget pk₁ log items).isSome then
        let hs ← saltedAggQueryList a items
        return decide (pair sig.elem g₁ = (hs.map fun (e, h) => pair h e.pk).sum)
      else return false
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let y ← ProbOracleComp.query (a, ⟨pk₁, m⟩)
        saltedAggLoop pair g₁ maxAgg sk a B rem' (m :: log) (some (st', sk • y))

/-- Adaptive `q`-signing-query aggregate `EUF-CMA` experiment with max aggregate size `maxAgg`:
samples uniform nonzero secret key `sk <- F*` and uniform public salt `a <- Salt`, then runs
`saltedAggLoop`. -/
@[expose] public noncomputable def saltedAggExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq Gₜ] (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (maxAgg q : ℕ)
    (B : SaltedAggOnline G₁ Salt M G₀ State) :
    ProbOracleComp (fun _ : Salt × SaltedAggEntry G₁ M => G₀) Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedAggLoop pair g₁ maxAgg (sk : F) a B q [] none

/-- The `AI-ROM` adaptive `q`-signing-query aggregate `EUF-CMA` game. -/
@[expose] public noncomputable def saltedAggGame [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype G₁] [DecidableEq G₁]
    [Fintype M] [DecidableEq M] [Fintype G₀] [DecidableEq Gₜ] {S : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (maxAgg q : ℕ)
    (A : SaltedAggAdversary G₁ Salt M G₀ State S) : Game :=
  airomGame (saltedAggExp pair g₁ maxAgg q) A

/-- Key-only (`EUF-KOA`, zero signing queries) aggregate unforgeability experiment with max
aggregate size `maxAgg`. -/
@[expose] public noncomputable def saltedAggKoaExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq Gₜ] (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (maxAgg : ℕ)
    (B : SaltedAggKoaOnline G₁ Salt M G₀) :
    ProbOracleComp (fun _ : Salt × SaltedAggEntry G₁ M => G₀) Bool :=
  saltedAggExp (State := Unit) pair g₁ maxAgg 0 (saltedAggKoaToCma B)

/-- The `AI-ROM` key-only (`EUF-KOA`) aggregate unforgeability game. -/
@[expose] public noncomputable def saltedAggKoaGame [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype G₁] [DecidableEq G₁]
    [Fintype M] [DecidableEq M] [Fintype G₀] [DecidableEq Gₜ] {S : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (maxAgg : ℕ)
    (A : SaltedAggKoaAdversary G₁ Salt M G₀ S) : Game :=
  airomGame (saltedAggKoaExp pair g₁ maxAgg) A

private theorem isQueryBounded_saltedAggLoop [DecidableEq Salt] [DecidableEq G₁]
    [DecidableEq M] [DecidableEq Gₜ] {T : ℕ} (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (maxAgg : ℕ) (sk : F) (a : Salt) {B : SaltedAggOnline G₁ Salt M G₀ State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × G₀)),
      (saltedAggLoop pair g₁ maxAgg sk a B rem log st).IsQueryBounded ((rem + 1) * T + rem + maxAgg)
  | 0, log, st => by
    unfold saltedAggLoop
    refine ((hB _).bind (m := maxAgg) fun resp => ?_).mono (le_of_eq (by ring))
    cases resp with
    | forge items sig =>
      dsimp only
      split_ifs with hcond
      · exact ((isQueryBounded_saltedAggQueryList a items).bind fun _ => .pure _ 0).mono
          (by omega)
      · exact .pure false maxAgg
    | sign _ _ => exact .pure false maxAgg
  | rem' + 1, log, st => by
    unfold saltedAggLoop
    have heq : T + (1 + ((rem' + 1) * T + rem' + maxAgg)) = (rem' + 2) * T + (rem' + 1) + maxAgg :=
      by ring
    refine ((hB _).bind fun resp => ?_).mono heq.le
    cases resp with
    | forge items sig =>
      dsimp only
      split_ifs with hcond
      · exact ((isQueryBounded_saltedAggQueryList a items).bind fun _ => .pure _ 0).mono
          (by omega)
      · exact .pure false _
    | sign m st' =>
      exact (IsQueryBounded.query (a, ⟨sk • g₁, m⟩)).bind fun y =>
        isQueryBounded_saltedAggLoop pair g₁ maxAgg sk a hB rem' (m :: log) (some (st', sk • y))

/-- `saltedAggExp` lifts a per-round `T`-query adversary to a `((q + 1) * T + q + maxAgg)`-query
experiment. -/
public theorem isQueryBounded_saltedAggExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq Gₜ] {maxAgg q T : ℕ} (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    {B : SaltedAggOnline G₁ Salt M G₀ State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedAggExp pair g₁ maxAgg q B).IsQueryBounded ((q + 1) * T + q + maxAgg) := by
  unfold saltedAggExp
  simpa using (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      isQueryBounded_saltedAggLoop pair g₁ maxAgg (sk : F) a hB q [] none

/-- `saltedAggKoaExp` lifts a `T`-query key-only aggregate adversary to a `(T + maxAgg)`-query
experiment. -/
public theorem isQueryBounded_saltedAggKoaExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq Gₜ] {maxAgg T : ℕ} (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    {B : SaltedAggKoaOnline G₁ Salt M G₀} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedAggKoaExp pair g₁ maxAgg B).IsQueryBounded (T + maxAgg) :=
  (isQueryBounded_saltedAggExp (maxAgg := maxAgg) (q := 0) pair g₁
    (isQueryBounded_saltedAggKoaToCma hB)).mono (by omega)

private theorem saltedAggLoop_eq_false_of_zero_or_empty [DecidableEq Salt] [DecidableEq G₁]
    [DecidableEq M] [DecidableEq Gₜ] (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (maxAgg : ℕ)
    (sk : F) (a : Salt) (B : SaltedAggOnline G₁ Salt M G₀ State)
    (H : Salt × SaltedAggEntry G₁ M → G₀) (hbad : maxAgg = 0 ∨ IsEmpty M) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × G₀)),
      ProbComp.eval ((saltedAggLoop pair g₁ maxAgg sk a B rem log st).run fun x => pure (H x)) =
        PMF.pure false
  | rem, log, st => by
    rw [saltedAggLoop, run_bind, ProbComp.eval_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun resp _ =>
      ?_).trans (PMF.bind_const _ _)
    cases resp with
    | forge items sig =>
      have hfalse : ¬ (items.length ≤ maxAgg ∧ items.Nodup ∧ sig.salt = a ∧
          (saltedAggFindTarget (sk • g₁) log items).isSome) := by
        rintro ⟨hlen, _, _, hsome⟩
        rcases (saltedAggFindTarget_isSome_iff _ _ _).mp hsome with ⟨e, he, _, _⟩
        rcases hbad with rfl | hE
        · exact absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen) ▸ he) List.not_mem_nil
        · exact hE.false e.msg
      dsimp only
      rw [ite_eq_right hfalse]
      simp [run_pure, ProbComp.eval_pure]
    | sign _ _ =>
      cases rem with
      | zero => simp [run_pure, ProbComp.eval_pure]
      | succ rem' =>
        simp only [run_bind, run_query, pure_bind]
        exact saltedAggLoop_eq_false_of_zero_or_empty pair g₁ maxAgg sk a B H hbad rem' _ _

/-- When `maxAgg = 0` or `IsEmpty M`, `saltedAggExp` always evaluates to `false` under every oracle
`H` and online adversary `B`. -/
public theorem saltedAggExp_eq_false_of_zero_or_empty [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq Gₜ] (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (maxAgg q : ℕ)
    (B : SaltedAggOnline G₁ Salt M G₀ State) (H : Salt × SaltedAggEntry G₁ M → G₀)
    (hbad : maxAgg = 0 ∨ IsEmpty M) :
    ProbComp.eval ((saltedAggExp pair g₁ maxAgg q B).run fun x => pure (H x)) = PMF.pure false := by
  unfold saltedAggExp
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun sk _ => ?_).trans
    (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ => ?_).trans
    (PMF.bind_const _ _)
  exact saltedAggLoop_eq_false_of_zero_or_empty pair g₁ maxAgg (sk : F) a B H hbad q [] none

end Experiments

/-! ### Trapdoor-Free Bellare-Rogaway Aggregate Co-CDH Target Games -/

/-- Trapdoor-free Bellare-Rogaway stateful RO handler for salted BGLS aggregate signatures:
answers off-salt queries `a' != a` from `H0`, answers non-challenge public keys `e.pk != pk1` on
salt `a` with `r e * g0`, and delegates challenge-key queries `(a, (pk1, m))` to
`SaltedFDH.saltedFdhPlantOracle` planting the co-CDH target `y : G0` at the `targetIdx`-th fresh
challenge-key query. Uses only `(g0, pk1)` (never `sk`). -/
@[expose] public def saltedAggPlantOracle {F G₀ G₁ Salt M : Type} [SMul F G₀]
    [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    (g₀ : G₀) (pk₁ : G₁) (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀)
    (r : SaltedAggEntry G₁ M → F) (y : G₀) (targetIdx : ℕ) :
    (Salt × SaltedAggEntry G₁ M) → StateT (SaltedFdhSimState M) ProbComp G₀ :=
  fun (a', e) sim =>
    if a' ≠ a then pure (H0 (a', e), sim)
    else if e.pk = pk₁ then
      saltedFdhPlantOracle (PK := Unit) (fun _ x => x) () () (fun _ => y)
        (fun m => r ⟨pk₁, m⟩ • g₀) y targetIdx ((), e.msg) sim
    else pure (r e • g₀, sim)

section TargetGame

variable {F G₀ G₁ Salt M State : Type}
  [Semiring F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommMonoid G₁] [Module F G₁]

/-- Trapdoor-free BGLS aggregate peeling: given an aggregate signature element `elem` and selected
target `(pk1, target)`, subtracts `r e * psi e.pk` for every other entry `e` in `items.erase
{ pk := pk1, msg := target }`. Uses only `psi` and `r` (never any secret key). -/
@[expose] public def saltedAggPeel [DecidableEq G₁] [DecidableEq M]
    (ψ : G₁ →ₗ[F] G₀) (r : SaltedAggEntry G₁ M → F) (pk₁ : G₁) (target : M)
    (items : List (SaltedAggEntry G₁ M)) (elem : G₀) : G₀ :=
  elem - ((items.erase ⟨pk₁, target⟩).map fun e => r e • ψ e.pk).sum

/-- Trapdoor-free Bellare-Rogaway aggregate co-CDH simulation loop: receives only `(pk0, pk1, y) =
(sk * g0, sk * g1, y)` and homomorphism `psi : G1 ->_l[F] G0` (never `sk`), answers honest signing
queries with `r { pk := pk1, msg := m } * pk0`, and peels all non-target entries off a candidate
forgery via `saltedAggPeel`. -/
@[expose] public noncomputable def saltedAggSimLoop [DecidableEq Salt] [DecidableEq G₁]
    [DecidableEq M] (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (pk₀ : G₀) (pk₁ : G₁) (maxAgg : ℕ)
    (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀) (r : SaltedAggEntry G₁ M → F)
    (y : G₀) (targetIdx : ℕ) (B : SaltedAggOnline G₁ Salt M G₀ State) :
    ℕ → List M → Option (State × G₀) → SaltedFdhSimState M → ProbComp (Option G₀)
  | rem, log, st, sim => do
    let (resp, sim') ←
      (ProbOracleComp.runState (B ⟨pk₁, a, st⟩)
        (saltedAggPlantOracle g₀ pk₁ a H0 r y targetIdx)).run sim
    match resp with
    | .forge items sig =>
      if items.length ≤ maxAgg ∧ items.Nodup ∧ sig.salt = a then
        match saltedAggFindTarget pk₁ log items with
        | some mStar => return some (saltedAggPeel ψ r pk₁ mStar items sig.elem)
        | none => return none
      else return none
    | .sign m st' =>
      match rem with
      | 0 => return none
      | rem' + 1 =>
        let sim'' : SaltedFdhSimState M := ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩
        saltedAggSimLoop g₀ ψ pk₀ pk₁ maxAgg a H0 r y targetIdx B rem' (m :: log)
          (some (st', r ⟨pk₁, m⟩ • pk₀)) sim''

/-- Trapdoor-free Bellare-Rogaway aggregate co-CDH target game for adaptive `EUF-CMA`: samples
uniform `sk <- F*`, uniform target `y <- G0`, public salt `a <- Salt`, base oracle `H0 <- O.toPMF`,
scalar table `r <- uniformOracle (SaltedAggEntry G1 M) F`, and target index
`idx <- Fin ((q + 1) * T)`, runs `saltedAggSimLoop` using only `(sk * g0, sk * g1, y)` (never
`sk`), and accepts iff the peeled output `some w` solves co-CDH `w = (sk : F) * y`. Returns
`PMF.pure false` when `T = 0` or `maxAgg = 0`. Carries no adversary efficiency class or reduction
efficiency witness, so bounding it directly is an intermediate reduction step rather than a
standalone computational co-CDH hardness assumption (tracked in #25914). -/
@[expose] public noncomputable def saltedAggCDHGame [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁) (maxAgg q T : ℕ)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggOnline G₁ Salt M G₀ State) : Game :=
  if hQ : 0 < maxAgg ∧ 0 < T then
    haveI : Nonempty (Fin ((q + 1) * T)) :=
      ⟨⟨0, Nat.mul_pos (Nat.succ_pos q) hQ.2⟩⟩
    (PMF.uniformOfFintype Fˣ).bind fun sk =>
      (PMF.uniformOfFintype G₀).bind fun y =>
        (PMF.uniformOfFintype Salt).bind fun a =>
          O.toPMF.bind fun H0 =>
            (uniformOracle (SaltedAggEntry G₁ M) F).bind fun r =>
              (PMF.uniformOfFintype (Fin ((q + 1) * T))).bind fun idx =>
                ProbComp.eval do
                  let out ← saltedAggSimLoop g₀ ψ ((sk : F) • g₀) ((sk : F) • g₁) maxAgg a H0 r y
                    idx.val B q [] none ⟨[], 0, none⟩
                  return match out with
                    | none => false
                    | some w => decide (w = (sk : F) • y)
  else PMF.pure false

/-- Trapdoor-free Bellare-Rogaway aggregate co-CDH target game for key-only (`EUF-KOA`) aggregate
adversaries (`q = 0`, target index `idx <- Fin T`; intermediate reduction step tracked in #25914).
-/
@[expose] public noncomputable def saltedAggKoaCDHGame [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁) (maxAgg T : ℕ)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggKoaOnline G₁ Salt M G₀) : Game :=
  saltedAggCDHGame (State := Unit) g₀ ψ g₁ maxAgg 0 T O (saltedAggKoaToCma B)

/-- When `T = 0`, `saltedAggCDHGame` returns `PMF.pure false`. -/
@[simp] public theorem saltedAggCDHGame_zero_queries [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁) (maxAgg q : ℕ)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggOnline G₁ Salt M G₀ State) :
    saltedAggCDHGame g₀ ψ g₁ maxAgg q 0 O B = PMF.pure false := by
  simp [saltedAggCDHGame]

/-- When `maxAgg = 0`, `saltedAggCDHGame` returns `PMF.pure false`. -/
@[simp] public theorem saltedAggCDHGame_zero_maxAgg [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁) (q T : ℕ)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggOnline G₁ Salt M G₀ State) :
    saltedAggCDHGame g₀ ψ g₁ 0 q T O B = PMF.pure false := by
  simp [saltedAggCDHGame]

/-- When `T = 0`, `saltedAggKoaCDHGame` returns `PMF.pure false`. -/
@[simp] public theorem saltedAggKoaCDHGame_zero_queries [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁) (maxAgg : ℕ)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggKoaOnline G₁ Salt M G₀) :
    saltedAggKoaCDHGame g₀ ψ g₁ maxAgg 0 O B = PMF.pure false := by
  simp [saltedAggKoaCDHGame]

/-- When `maxAgg = 0`, `saltedAggKoaCDHGame` returns `PMF.pure false`. -/
@[simp] public theorem saltedAggKoaCDHGame_zero_maxAgg [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁) (T : ℕ)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggKoaOnline G₁ Salt M G₀) :
    saltedAggKoaCDHGame g₀ ψ g₁ 0 T O B = PMF.pure false := by
  simp [saltedAggKoaCDHGame]

private theorem uniform_eq_smul_prob [Fintype G₀] [DecidableEq G₀] (sk : Fˣ) (w0 : G₀) :
    ((PMF.uniformOfFintype G₀).bind fun y => PMF.pure (decide (w0 = (sk : F) • y))) true =
      (Fintype.card G₀ : ENNReal)⁻¹ := by
  let e : G₀ ≃ G₀ :=
    { toFun := fun y => (sk : F) • y
      invFun := fun z => ((sk⁻¹ : Fˣ) : F) • z
      left_inv := fun y => by simp [← mul_smul]
      right_inv := fun z => by simp [← mul_smul] }
  change ((PMF.uniformOfFintype G₀).bind fun y => PMF.pure (decide (w0 = e y))) true = _
  rw [Probability.PMF.uniformOfFintype_bind_equiv e fun z => PMF.pure (decide (w0 = z)),
    PMF.bind_apply, tsum_fintype, Finset.sum_eq_single w0]
  · simp [PMF.uniformOfFintype_apply]
  · intro z _ hne
    simp [Ne.symm hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Trapdoor-free sanity witness: a constant adversary submitting `[{ pk := c.pk, msg := m0 }]` with
fixed `w0` wins `saltedAggCDHGame` with exact probability `1 / |G0|` (never `1`) whenever
`0 < maxAgg` and `0 < T`. -/
public theorem succProbability_saltedAggCDHGame_const [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    {P maxAgg q T : ℕ} (hM : 0 < maxAgg) (hT : 0 < T)
    (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P) (m0 : M) (w0 : G₀) :
    (Game.succProbability (saltedAggCDHGame (State := State) g₀ ψ g₁ maxAgg q T O
      fun c => pure (.forge [⟨c.pk, m0⟩] ⟨c.salt, w0⟩)) : ℝ) = 1 / (Fintype.card G₀ : ℝ) := by
  have hQ : 0 < maxAgg ∧ 0 < T := ⟨hM, hT⟩
  have hsim (sk : Fˣ) (y : G₀) (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀)
      (r : SaltedAggEntry G₁ M → F) (idx : ℕ) :
      ProbComp.eval (do
        let out ← saltedAggSimLoop (State := State) g₀ ψ ((sk : F) • g₀) ((sk : F) • g₁) maxAgg a
          H0 r y idx (fun c => pure (.forge [⟨c.pk, m0⟩] ⟨c.salt, w0⟩)) q [] none ⟨[], 0, none⟩
        return match out with | none => false | some w => decide (w = (sk : F) • y)) =
      PMF.pure (decide (w0 = (sk : F) • y)) := by
    rw [saltedAggSimLoop]
    simp only [runState_pure, StateT.run_pure, pure_bind, List.length_singleton,
      Nat.succ_le_of_lt hM, List.nodup_singleton, ↓reduceIte, saltedAggFindTarget,
      List.find?_singleton, List.not_mem_nil, not_false_eq_true, and_self, decide_true,
      Option.map_some, saltedAggPeel, List.erase_cons_head, List.map_nil, List.sum_nil, sub_zero,
      ProbComp.eval_pure]
  have heq : (saltedAggCDHGame (State := State) g₀ ψ g₁ maxAgg q T O
      fun c => pure (.forge [⟨c.pk, m0⟩] ⟨c.salt, w0⟩)) true = (Fintype.card G₀ : ENNReal)⁻¹ := by
    unfold saltedAggCDHGame
    rw [dite_eq_left hQ]
    simp_rw [hsim, PMF.bind_const]
    rw [PMF.bind_apply]
    simp_rw [uniform_eq_smul_prob]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Trapdoor-free sanity witness: a constant key-only adversary submitting
`[{ pk := c.pk, msg := m0 }]` with fixed `w0` wins `saltedAggKoaCDHGame` with exact probability
`1 / |G0|` (never `1`). -/
public theorem succProbability_saltedAggKoaCDHGame_const [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    {P maxAgg T : ℕ} (hM : 0 < maxAgg) (hT : 0 < T)
    (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P) (m0 : M) (w0 : G₀) :
    (Game.succProbability (saltedAggKoaCDHGame g₀ ψ g₁ maxAgg T O
      fun c => pure ([⟨c.pk, m0⟩], ⟨c.salt, w0⟩)) : ℝ) = 1 / (Fintype.card G₀ : ℝ) := by
  unfold saltedAggKoaCDHGame saltedAggKoaToCma
  simpa only [pure_bind] using
    succProbability_saltedAggCDHGame_const (State := Unit) (q := 0) hM hT g₀ ψ g₁ O m0 w0

end TargetGame

end Cslib.Crypto.AIROM.SaltedAggregateSig
