/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Defs
public import CslibFrontier.Crypto.Protocols.Threshold.BLS.Algebraic
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount

/-!
# Salted Random-Oracle Blind BLS Signatures: Definitions

Scheme, exact correctness, adaptive one-more unforgeability experiment/game, query-count bounds,
and trapdoor-free One-More CDH / single-target CDH target games for Boldyreva-style pairing-based
salted random-oracle Blind BLS signatures over a finite field `F` and bilinear pairing
`pair : G0 ->_l[F] G1 ->_l[F] Gt` with generators `g0 : G0`, `g1 : G1` and salted hash
`H : Salt x M -> G0`.

A key pair has secret key `sk : F^*` and public key pair `(pk0, pk1) = (sk * g0, sk * g1)`.
To blind message `m` under public salt `a`, a user samples a uniform blinding scalar `r : F` and
sends `y = H (a, m) + r * g0`. The signer replies `s' = sk * y`, and the user unblinds
`sigma = s' - r * pk0 = sk * H (a, m)`. Verification checks `pair sigma g1 = pair (H (a, m)) pk1`
(reusing `Cslib.Crypto.Protocols.Threshold.BLS.verifySig`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsBlind`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsSign`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsUnblind`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsVerify`: scheme algorithms.
* `Cslib.Crypto.AIROM.SaltedBlindBLS.BlindBlsChallenge`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.BlindBlsQuery`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.BlindBlsOnline`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.BlindBlsAdversary`: adversary interfaces.
* `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsVerifyAll`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsLoop`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsExp`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsGame`: adaptive `q`-signing-query one-more
  unforgeability experiment and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedBlindBLS.omCdhOracle`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.omCdhWin`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsOmCdhLoop`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsOmCdhGame`: trapdoor-free One-More CDH target game
  (general `q`).
* `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsCdhGame`: trapdoor-free single-target CDH target game
  (for `q = 0`).

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsUnblind_sign_blind`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsVerify_unblind_sign`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsVerify_iff_eq_smul`: exact correctness and uniqueness.
* `Cslib.Crypto.AIROM.SaltedBlindBLS.isQueryBounded_blindBlsExp`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.isQueryBounded_blindBlsOmCdhLoop`: query bounds.
* `Cslib.Crypto.AIROM.SaltedBlindBLS.succProbability_blindBlsOmCdhGame_const`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.succProbability_blindBlsCdhGame_const`: exact `1 / |G0|`
  constant-adversary sanity checks.
-/

namespace Cslib.Crypto.AIROM.SaltedBlindBLS

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedBlindSig
open Cslib.Crypto.AIROM.SaltedFDH
open Cslib.Crypto.Protocols.Threshold
open scoped ENNReal

/-! ### Scheme and Exact Correctness -/

section Scheme

variable {F G₀ G₁ Gₜ Salt M : Type} [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- User blinding: `y = H (a, m) + r * g0` for blinding scalar `r : F`. -/
@[expose] public def blindBlsBlind (g₀ : G₀) (H : Salt × M → G₀)
    (a : Salt) (m : M) (r : F) : G₀ :=
  H (a, m) + r • g₀

/-- Signer response on a blinded value `y : G0`: `(sk : F) * y`. -/
@[expose] public def blindBlsSign (sk : Fˣ) (y : G₀) : G₀ :=
  (sk : F) • y

/-- User unblinding: `sigma = s' - r * pk0`. -/
@[expose] public def blindBlsUnblind (pk₀ : G₀) (r : F) (s' : G₀) : G₀ :=
  s' - r • pk₀

/-- Pairing verification of `sigma` on `m` under verification key `pk1` and public salt `a`:
checks `BLS.verifySig pair g1 pk1 (H (a, m)) sigma`, i.e., `pair sigma g1 = pair (H (a, m)) pk1`.
-/
@[expose] public def blindBlsVerify [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (H : Salt × M → G₀)
    (pk₁ : G₁) (a : Salt) (m : M) (σ : G₀) : Bool :=
  decide (pair σ g₁ = pair (H (a, m)) pk₁)

/-- `blindBlsVerify` accepts iff `Threshold.BLS.verifySig` holds. -/
public theorem blindBlsVerify_eq_true_iff_verifySig [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (H : Salt × M → G₀)
    (pk₁ : G₁) (a : Salt) (m : M) (σ : G₀) :
    blindBlsVerify pair g₁ H pk₁ a m σ = true ↔ BLS.verifySig pair g₁ pk₁ (H (a, m)) σ := by
  simp [blindBlsVerify, BLS.verifySig]

/-- Unblinding an honest signer response yields the deterministic salted BLS signature
`(sk : F) * H (a, m)`, independent of the blinding factor `r`. -/
public theorem blindBlsUnblind_sign_blind (g₀ : G₀) (H : Salt × M → G₀)
    (sk : Fˣ) (a : Salt) (m : M) (r : F) :
    blindBlsUnblind ((sk : F) • g₀) r (blindBlsSign sk (blindBlsBlind g₀ H a m r)) =
      (sk : F) • H (a, m) := by
  simp only [blindBlsUnblind, blindBlsSign, blindBlsBlind, smul_add, ← mul_smul,
    mul_comm (sk : F) r, add_sub_cancel_right]

/-- Exact correctness of salted Blind BLS: unblinding an honest blind-signing response always
passes pairing verification. -/
@[simp] public theorem blindBlsVerify_unblind_sign [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁) (H : Salt × M → G₀)
    (sk : Fˣ) (a : Salt) (m : M) (r : F) :
    blindBlsVerify pair g₁ H ((sk : F) • g₁) a m
      (blindBlsUnblind ((sk : F) • g₀) r (blindBlsSign sk (blindBlsBlind g₀ H a m r))) = true := by
  rw [blindBlsVerify, blindBlsUnblind_sign_blind, LinearMap.map_smul₂, map_smul,
    decide_eq_true_eq]

/-- Signature uniqueness: when `sigma |-> pair sigma g1` is injective, `sigma` passes
`blindBlsVerify` under `pk1 = sk * g1` iff `sigma = sk * H (a, m)`. -/
public theorem blindBlsVerify_iff_eq_smul [DecidableEq Gₜ]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (H : Salt × M → G₀) (sk : Fˣ) (a : Salt) (m : M) (σ : G₀) :
    blindBlsVerify pair g₁ H ((sk : F) • g₁) a m σ = true ↔ σ = (sk : F) • H (a, m) := by
  rw [blindBlsVerify_eq_true_iff_verifySig]
  exact BLS.verifySig_iff_eq_smul hpair rfl (H (a, m)) σ

end Scheme

/-! ### One-More Unforgeability Experiment and `AI-ROM` Game -/

/-- Per-round input delivered to a Blind BLS one-more forger: public key pair `(pk0, pk1)`,
public per-key salt `salt`, and optional `(state, response)` from the previous blind-signing
query. -/
public structure BlindBlsChallenge (G₀ G₁ Salt State : Type) where
  /-- Public key element `sk * g0` in `G0` used for user unblinding. -/
  pk₀ : G₀
  /-- Verification key element `sk * g1` in `G1`. -/
  pk₁ : G₁
  /-- Public per-key salt. -/
  salt : Salt
  /-- Adversary state and signer response from the previous round, if any. -/
  reply : Option (State × G₀)

/-- One-more forger action: request a blind-signing response on `blinded`, or submit a list of
claimed `(message, signature)` forgeries. -/
public inductive BlindBlsQuery (M G₀ State : Type) where
  /-- Request the blind-signing response `sk * blinded`, passing `nextState` to the next round. -/
  | sign (blinded : G₀) (nextState : State)
  /-- Submit the claimed message-signature forgery list. -/
  | forge (out : List (M × G₀))

/-- Online adaptive Blind BLS one-more forger callback. -/
public abbrev BlindBlsOnline (G₀ G₁ Salt M State : Type) : Type :=
  BlindBlsChallenge G₀ G₁ Salt State →
    ProbOracleComp (fun _ : Salt × M => G₀) (BlindBlsQuery M G₀ State)

/-- `(S, T)`-`AI-ROM` adaptive Blind BLS one-more forger. -/
public abbrev BlindBlsAdversary (G₀ G₁ Salt M State : Type) (S : ℕ) : Type :=
  AIROMAdversary (Salt × M) G₀ S (BlindBlsChallenge G₀ G₁ Salt State) (BlindBlsQuery M G₀ State)

section Experiment

variable {F G₀ G₁ Gₜ Salt M State : Type} [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Verify every pair `(m, sigma)` in `out` by querying `H (a, m)` and checking
`pair sigma g1 = pair (H (a, m)) pk1`. -/
@[expose] public def blindBlsVerifyAll [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ pk₁ : G₁) (a : Salt) :
    List (M × G₀) → ProbOracleComp (fun _ : Salt × M => G₀) Bool
  | [] => pure true
  | (m, σ) :: rest => do
    let h ← ProbOracleComp.query (a, m)
    let b ← blindBlsVerifyAll pair g₁ pk₁ a rest
    return (decide (pair σ g₁ = pair h pk₁) && b)

/-- Adaptive Blind BLS one-more unforgeability loop with `rem` remaining blind-signing queries,
`used` answered queries, and previous reply `st`. A forgery list `out` wins iff it has exactly
`used + 1` pairwise distinct messages and every pair passes pairing verification. -/
@[expose] public noncomputable def blindBlsLoop [DecidableEq M] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁) (sk : Fˣ) (a : Salt)
    (B : BlindBlsOnline G₀ G₁ Salt M State) :
    ℕ → ℕ → Option (State × G₀) → ProbOracleComp (fun _ : Salt × M => G₀) Bool
  | rem, used, st => do
    match ← B ⟨(sk : F) • g₀, (sk : F) • g₁, a, st⟩ with
    | .forge out =>
      if out.length = used + 1 ∧ (out.map Prod.fst).Nodup then
        blindBlsVerifyAll pair g₁ ((sk : F) • g₁) a out
      else return false
    | .sign y st' =>
      match rem with
      | 0 => return false
      | rem' + 1 => blindBlsLoop pair g₀ g₁ sk a B rem' (used + 1) (some (st', (sk : F) • y))

/-- Adaptive `q`-blind-signing-query one-more unforgeability experiment for salted Blind BLS:
samples uniform `sk <- F^*` and public salt `a <- Salt`, then runs `blindBlsLoop`. -/
@[expose] public noncomputable def blindBlsExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq M] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁) (q : ℕ)
    (B : BlindBlsOnline G₀ G₁ Salt M State) :
    ProbOracleComp (fun _ : Salt × M => G₀) Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  blindBlsLoop pair g₀ g₁ sk a B q 0 none

/-- The `AI-ROM` one-more unforgeability game for salted Blind BLS. -/
@[expose] public noncomputable def blindBlsGame [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype G₀] [DecidableEq Gₜ]
    {S : ℕ} (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁) (q : ℕ)
    (A : BlindBlsAdversary G₀ G₁ Salt M State S) : Game :=
  airomGame (blindBlsExp pair g₀ g₁ q) A

private theorem isQueryBounded_blindBlsVerifyAll [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ pk₁ : G₁) (a : Salt) :
    ∀ out : List (M × G₀), (blindBlsVerifyAll pair g₁ pk₁ a out).IsQueryBounded out.length
  | [] => .pure _ 0
  | (m, _) :: rest => by
    unfold blindBlsVerifyAll
    refine ((IsQueryBounded.query (a, m)).bind fun _ =>
      (isQueryBounded_blindBlsVerifyAll pair g₁ pk₁ a rest).bind fun _ => .pure _ 0).mono ?_
    simp [Nat.add_comm]

private theorem isQueryBounded_blindBlsLoop [DecidableEq M] [DecidableEq Gₜ] {T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁) (sk : Fˣ) (a : Salt)
    {B : BlindBlsOnline G₀ G₁ Salt M State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem used : ℕ) (st : Option (State × G₀)),
      (blindBlsLoop pair g₀ g₁ sk a B rem used st).IsQueryBounded ((rem + 1) * T + used + rem + 1)
  | rem, used, st => by
    unfold blindBlsLoop
    refine ((hB _).bind (m := rem * T + used + rem + 1) fun resp => ?_).mono (by
      ring_nf
      omega)
    cases resp with
    | forge out =>
      dsimp only
      by_cases hw : out.length = used + 1 ∧ (out.map Prod.fst).Nodup
      · rw [ite_eq_left hw]
        exact (isQueryBounded_blindBlsVerifyAll pair g₁ ((sk : F) • g₁) a out).mono (by omega)
      · rw [ite_eq_right hw]
        exact .pure _ _
    | sign y st' =>
      cases rem with
      | zero => exact .pure _ _
      | succ rem' =>
        exact (isQueryBounded_blindBlsLoop pair g₀ g₁ sk a hB rem' (used + 1)
          (some (st', (sk : F) • y))).mono (by
            ring_nf
            omega)

/-- `blindBlsExp` lifts a per-round `T`-query forger to a `((q + 1) * (T + 1))`-query experiment
(at most `(q + 1) * T` forger queries plus `q + 1` verification queries). -/
public theorem isQueryBounded_blindBlsExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq M] [DecidableEq Gₜ] {q T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    {B : BlindBlsOnline G₀ G₁ Salt M State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (blindBlsExp pair g₀ g₁ q B).IsQueryBounded ((q + 1) * (T + 1)) := by
  unfold blindBlsExp
  refine ((IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      isQueryBounded_blindBlsLoop pair g₀ g₁ sk a hB q 0 none).mono ?_
  ring_nf
  omega

end Experiment

/-! ### Trapdoor-Free One-More CDH and Single-Target CDH Target Games -/

section TargetGames

variable {F G₀ G₁ Salt M State : Type} [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]

/-- One-More CDH oracle for secret scalar `sk : F^*` and labelled uniform targets `t : M -> G0`:
a target query `.inl m` returns `t m`, and a DH query `.inr y` returns `sk * y` while incrementing
the DH-query counter. -/
@[expose] public def omCdhOracle (sk : Fˣ) (t : M → G₀) :
    (M ⊕ G₀) → StateT ℕ ProbComp G₀
  | .inl m => pure (t m)
  | .inr y => fun n => pure ((sk : F) • y, n + 1)

/-- One-More CDH winning check: after `n` DH queries, `out` contains exactly `n + 1` pairwise
distinct target labels `m` with `w = sk * t m`. -/
@[expose] public def omCdhWin [DecidableEq M] [DecidableEq G₀]
    (sk : Fˣ) (t : M → G₀) (n : ℕ) (out : List (M × G₀)) : Bool :=
  decide (out.length = n + 1 ∧ (out.map Prod.fst).Nodup) &&
    out.all fun p => decide (p.2 = (sk : F) • t p.1)

/-- Trapdoor-free One-More CDH loop: receives only public key pair `(pk0, pk1)` (never `sk`),
simulates the random oracle using `SaltedBlindSig.blindSigRoHandler` (routing salt-`a` queries to
`.inl m` and other salts to `H0`), routes blind-signing queries to `.inr y`, and returns the
forged `(label, solution)` list. -/
@[expose] public def blindBlsOmCdhLoop [DecidableEq Salt]
    (pk₀ : G₀) (pk₁ : G₁) (a : Salt) (H0 : Salt × M → G₀)
    (B : BlindBlsOnline G₀ G₁ Salt M State) :
    ℕ → Option (State × G₀) → ProbOracleComp (fun _ : M ⊕ G₀ => G₀) (List (M × G₀))
  | rem, st => do
    match ← (B ⟨pk₀, pk₁, a, st⟩).simulate (blindSigRoHandler a H0) with
    | .forge out => return out
    | .sign y st' =>
      match rem with
      | 0 => return []
      | rem' + 1 => do
        let s ← ProbOracleComp.query (.inr y)
        blindBlsOmCdhLoop pk₀ pk₁ a H0 B rem' (some (st', s))

omit [Field F] [AddCommGroup G₀] [Module F G₀] [AddCommGroup G₁] [Module F G₁] in
/-- `blindBlsOmCdhLoop` makes at most `(rem + 1) * T + rem` One-More CDH oracle queries when `B`
makes at most `T` random-oracle queries per round. -/
public theorem isQueryBounded_blindBlsOmCdhLoop [DecidableEq Salt] {T : ℕ}
    (pk₀ : G₀) (pk₁ : G₁) (a : Salt) (H0 : Salt × M → G₀)
    {B : BlindBlsOnline G₀ G₁ Salt M State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (st : Option (State × G₀)),
      (blindBlsOmCdhLoop pk₀ pk₁ a H0 B rem st).IsQueryBounded ((rem + 1) * T + rem)
  | rem, st => by
    unfold blindBlsOmCdhLoop
    have hsim : ((B ⟨pk₀, pk₁, a, st⟩).simulate (blindSigRoHandler a H0)).IsQueryBounded T :=
      (hB ⟨pk₀, pk₁, a, st⟩).simulate fun ⟨a', m⟩ => by
        by_cases ha : a' = a
        · simpa [blindSigRoHandler, ha] using IsQueryBounded.query (spec := fun _ : M ⊕ G₀ => G₀)
            (Sum.inl m)
        · simpa [blindSigRoHandler, ha] using
            (OracleComp.IsCostBounded.pure (H0 (a', m)) 1 :
              (pure (H0 (a', m)) : ProbOracleComp (fun _ : M ⊕ G₀ => G₀) G₀).IsQueryBounded 1)
    refine (hsim.bind (m := rem * T + rem) fun resp => ?_).mono (by
      ring_nf
      omega)
    cases resp with
    | forge _ => exact .pure _ _
    | sign y st' =>
      cases rem with
      | zero => exact .pure _ _
      | succ rem' =>
        refine ((IsQueryBounded.query (Sum.inr y)).bind (m := (rem' + 1) * T + rem') fun s =>
          isQueryBounded_blindBlsOmCdhLoop pk₀ pk₁ a H0 hB rem' (some (st', s))).mono ?_
        ring_nf
        omega

end TargetGames

section TargetGameDefs

variable {G₀ G₁ Salt M State : Type}

/-- Trapdoor-free One-More CDH target game for adaptive salted Blind BLS with at most `q`
blind-signing queries: samples `a <- Salt`, `H0 <- O.toPMF`, `sk <- F^*`, and uniform targets
`t <- M -> G0`, runs `blindBlsOmCdhLoop` with only `(sk * g0, sk * g1)` against `omCdhOracle sk t`,
and checks `omCdhWin`. Carries no adversary efficiency class or reduction efficiency certificate,
so bounding it directly is a conditional reduction step rather than a standalone computational
One-More CDH assumption. -/
@[expose] public noncomputable def blindBlsOmCdhGame (F : Type) [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (g₁ : G₁) (q : ℕ) (O : BitFixingOracle (Salt × M) G₀ P)
    (B : BlindBlsOnline G₀ G₁ Salt M State) : Game :=
  (PMF.uniformOfFintype Salt).bind fun a =>
    O.toPMF.bind fun H0 =>
      (PMF.uniformOfFintype Fˣ).bind fun sk =>
        (uniformOracle M G₀).bind fun t =>
          ProbComp.eval
            (((blindBlsOmCdhLoop ((sk : F) • g₀) ((sk : F) • g₁) a H0 B q none).runState
              (omCdhOracle sk t)).run 0 >>= fun z => pure (omCdhWin sk t z.2 z.1))

/-- Trapdoor-free single-target CDH game for zero-signing-query (`q = 0`) salted Blind BLS:
samples uniform `sk <- F^*`, `y <- G0`, `a <- Salt`, `H0 <- O.toPMF`, scalar table
`r <- uniformOracle M F`, and target index `idx <- Fin T`, runs `B` with only
`(sk * g0, sk * g1, a, none)` against `SaltedFDH.saltedFdhPlantOracle` (planting `y` at the
`idx`-th fresh salt-`a` RO query), and accepts iff `B` returns `.forge [(_, w)]` with
`w = sk * y`. Returns `PMF.pure false` when `T = 0`. Carries no adversary efficiency class or
reduction efficiency certificate. -/
@[expose] public noncomputable def blindBlsCdhGame (F : Type) [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (g₁ : G₁) (T : ℕ) (O : BitFixingOracle (Salt × M) G₀ P)
    (B : BlindBlsOnline G₀ G₁ Salt M State) : Game :=
  if hT : 0 < T then
    haveI : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
    (PMF.uniformOfFintype Fˣ).bind fun sk =>
      (PMF.uniformOfFintype G₀).bind fun y =>
        (PMF.uniformOfFintype Salt).bind fun a =>
          O.toPMF.bind fun H0 =>
            (uniformOracle M F).bind fun r =>
              (PMF.uniformOfFintype (Fin T)).bind fun idx =>
                ProbComp.eval do
                  let (resp, _) ←
                    (ProbOracleComp.runState (B ⟨(sk : F) • g₀, (sk : F) • g₁, a, none⟩)
                      (saltedFdhPlantOracle (PK := Unit) (fun _ x => x) () a H0
                        (fun m => r m • g₀) y idx.val)).run ⟨[], 0, none⟩
                  return match resp with
                    | .forge [(_, w)] => decide (w = (sk : F) • y)
                    | _ => false
  else PMF.pure false

/-- When `T = 0`, `blindBlsCdhGame` returns `PMF.pure false`. -/
@[simp] public theorem blindBlsCdhGame_zero_queries (F : Type) [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (g₁ : G₁) (O : BitFixingOracle (Salt × M) G₀ P)
    (B : BlindBlsOnline G₀ G₁ Salt M State) :
    blindBlsCdhGame F g₀ g₁ 0 O B = PMF.pure false := by
  simp [blindBlsCdhGame]

private theorem eval_const_smul_eq {F : Type} [Field F] [AddCommGroup G₀] [Module F G₀]
    [Fintype G₀] [DecidableEq G₀] (sk : Fˣ) (w0 : G₀) :
    ((PMF.uniformOfFintype G₀).bind fun y => PMF.pure (decide (w0 = (sk : F) • y))) true =
      (Fintype.card G₀ : ENNReal)⁻¹ := by
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single ((sk : F)⁻¹ • w0)]
  · simp [PMF.uniformOfFintype_apply, ← mul_smul]
  · intro y _ hne
    have hne' : w0 ≠ (sk : F) • y := fun heq =>
      hne (by rw [heq, ← mul_smul, inv_mul_cancel₀ sk.ne_zero, one_smul])
    simp [hne']
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Trapdoor-free sanity witness: a constant adversary outputting `[(m0, w0)]` wins
`blindBlsOmCdhGame` with exact probability `1 / |G0|` (never `0` and never `1` for `|G0| > 1`). -/
public theorem succProbability_blindBlsOmCdhGame_const (F : Type) [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] {P q : ℕ}
    (g₀ : G₀) (g₁ : G₁) (O : BitFixingOracle (Salt × M) G₀ P) (m0 : M) (w0 : G₀) :
    (Game.succProbability (blindBlsOmCdhGame (State := State) F g₀ g₁ q O
      fun _ => pure (.forge [(m0, w0)])) : ℝ) = 1 / (Fintype.card G₀ : ℝ) := by
  have hinner (sk : Fˣ) :
      ((uniformOracle M G₀).bind fun t => PMF.pure (decide (w0 = (sk : F) • t m0))) true =
        (Fintype.card G₀ : ENNReal)⁻¹ := by
    have heq : (uniformOracle M G₀).map (fun t : M → G₀ => t m0) = PMF.uniformOfFintype G₀ := by
      have hsplit := (PMF.uniformOfFintype_map_equiv (Equiv.funSplitAt m0 G₀)).symm
      rw [uniformOracle, show (fun t : M → G₀ => t m0) = Prod.fst ∘ Equiv.funSplitAt m0 G₀ from rfl,
        ← PMF.map_comp, ← hsplit]
      ext y
      rw [PMF.map_apply, tsum_fintype]
      have hne : (Fintype.card ({x : M // x ≠ m0} → G₀) : ENNReal) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have htop : (Fintype.card ({x : M // x ≠ m0} → G₀) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
      simp only [PMF.uniformOfFintype_apply, Fintype.sum_prod_type,
        Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card G₀ : ENNReal),
        ENNReal.mul_inv (Or.inl hne) (Or.inl htop)]
      rw [Finset.sum_eq_single y (fun z _ hz => by simp [Ne.symm hz]) (fun h =>
        absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hne htop, one_mul]
    rw [show ((uniformOracle M G₀).bind fun t => PMF.pure (decide (w0 = (sk : F) • t m0))) =
        ((uniformOracle M G₀).map (fun t => t m0)).bind fun y =>
          PMF.pure (decide (w0 = (sk : F) • y)) by
          rw [PMF.bind_map]
          rfl, heq]
    exact eval_const_smul_eq sk w0
  have hloop (a : Salt) (H0 : Salt × M → G₀) (sk : Fˣ) (t : M → G₀) :
      ProbComp.eval (((blindBlsOmCdhLoop ((sk : F) • g₀) ((sk : F) • g₁) a H0
          (fun _ => pure (BlindBlsQuery.forge (State := State) [(m0, w0)])) q none).runState
            (omCdhOracle sk t)).run 0 >>= fun z => pure (omCdhWin sk t z.2 z.1)) =
      PMF.pure (decide (w0 = (sk : F) • t m0)) := by
    rw [blindBlsOmCdhLoop]
    simp only [simulate_pure, runState_pure, StateT.run_pure, pure_bind, ProbComp.eval_pure,
      omCdhWin, List.length_singleton, List.map_cons, List.map_nil, List.nodup_singleton, and_self,
      decide_true, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
  have heq : (blindBlsOmCdhGame (State := State) F g₀ g₁ q O
      fun _ => pure (.forge [(m0, w0)])) true = (Fintype.card G₀ : ENNReal)⁻¹ := by
    unfold blindBlsOmCdhGame
    simp_rw [hloop, PMF.bind_const]
    rw [PMF.bind_apply]
    simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Trapdoor-free sanity witness: a constant adversary outputting `[(m0, w0)]` wins
`blindBlsCdhGame` with exact probability `1 / |G0|` for every `T > 0`. -/
public theorem succProbability_blindBlsCdhGame_const (F : Type) [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] {P T : ℕ} (hT : 0 < T)
    (g₀ : G₀) (g₁ : G₁) (O : BitFixingOracle (Salt × M) G₀ P) (m0 : M) (w0 : G₀) :
    (Game.succProbability (blindBlsCdhGame (State := State) F g₀ g₁ T O
      fun _ => pure (.forge [(m0, w0)])) : ℝ) = 1 / (Fintype.card G₀ : ℝ) := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have heq : (blindBlsCdhGame (State := State) F g₀ g₁ T O
      fun _ => pure (.forge [(m0, w0)])) true = (Fintype.card G₀ : ENNReal)⁻¹ := by
    unfold blindBlsCdhGame
    rw [dite_eq_left hT]
    simp only [runState_pure, StateT.run_pure, pure_bind, ProbComp.eval_pure, PMF.bind_const]
    rw [PMF.bind_apply]
    simp_rw [eval_const_smul_eq]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

end TargetGameDefs

end Cslib.Crypto.AIROM.SaltedBlindBLS
