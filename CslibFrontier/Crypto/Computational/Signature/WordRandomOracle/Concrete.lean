/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
import CslibFrontier.Computability.Probabilistic.Oracle.ReplayParameter
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete security for word-oracle random-oracle signatures

This module adds concrete `Game.SuccWithin` transfers, query/channel budget preservation,
concrete-to-asymptotic bridges, and SUF-CMA vs. EUF-CMA separation witnesses on top of
`CslibFrontier.Crypto.Computational.Signature.WordRandomOracle`.

* `Cslib.Crypto.Protocols.ROMSignature.wordSigningCost` and
  `Cslib.Crypto.Protocols.ROMSignature.wordHashCost`: per-call costs on native `Bool`-channel
  word programs, preserved by `routeWordProgram` alongside total query counts
  (`isCostBounded_signing_routeWordProgram`, `isCostBounded_hash_routeWordProgram`,
  `isQueryBounded_routeWordProgram`).
* `Cslib.Crypto.Protocols.ROMSignature.succWithin_wordEufCmaGame_of_wordSufCmaGame`: concrete
  `SUF-CMA → EUF-CMA` transfer over an arbitrary resource predicate `Within`.
* `Cslib.Crypto.Protocols.ROMSignature.WithinKeyQueries` and
  `Cslib.Crypto.Protocols.ROMSignature.WithinKeyTimeAndQueries`: concrete key-length-bounded query
  and `(WithinOracleTimeUpTo, q)` resource predicates for `wordEufCmaGame` and `wordSufCmaGame`,
  bridging back to asymptotic `EUFCMA` and `SUFCMA` via `Game.SuccWithin.indistinguishable`.
* `Cslib.Crypto.Protocols.ROMSignature.eufCma_of_succWithin_callBounded` and
  `Cslib.Crypto.Protocols.ROMSignature.sufCma_of_succWithin_callBounded`: concrete-to-asymptotic
  bridges from typed `(signs, hashes)` `Forger.CallBounded` bounds to native `EUFCMA` and `SUFCMA`
  via `savedCoinForger`.
* `Cslib.Crypto.Protocols.ROMSignature.tweakForger`: a `1`-query oracle-PPT malleability forger
  that always loses `wordEufCmaGame` (`= PMF.pure false`) while winning `wordSufCmaGame` with
  probability `1`, refuting concrete `SuccWithin` and asymptotic `SUFCMA` for tweakable schemes.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.ROMSignature

open Probability OracleComp Turing.MultiTapeTM
open scoped NNReal

/-! ### Channel-split and total query budgets under `routeWordProgram` -/

/-- Native `Bool`-channel cost charging `1` per signing request (`op = false`) and `0` per hash
request (`op = true`). -/
def wordSigningCost : Bool × List Bool → ℕ
  | (false, _) => 1
  | (true, _) => 0

/-- Native `Bool`-channel cost charging `0` per signing request (`op = false`) and `1` per hash
request (`op = true`). -/
def wordHashCost : Bool × List Bool → ℕ
  | (false, _) => 0
  | (true, _) => 1

private theorem isCostBounded_routeWordProgram {Digest α : Type}
    (digestEncoding : Digest ↪ List Bool) {wordCost : Bool × List Bool → ℕ}
    {typedCost : List Bool ⊕ List Bool → ℕ}
    (halign : ∀ (op : Bool) (word : List Bool),
      OracleComp.IsCostBounded typedCost (wordQuery digestEncoding op word)
        (wordCost (op, word)))
    {p : WordOracleComp Bool α} {B : ℕ}
    (hp : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) wordCost) p B) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) typedCost)
      (routeWordProgram digestEncoding p) B := by
  dsimp only [routeWordProgram]
  refine hp.interpret fun q => ?_
  rcases q with k | ⟨op, word⟩
  · simpa [OracleComp.sumHandler] using
      ProbOracleComp.isCostBounded_sample typedCost (ProbComp.unifFin k)
  · simpa [OracleComp.sumHandler, liftOracleForger] using
      ProbOracleComp.isCostBounded_interpret_query (halign op word)

/-- Signing-call budgets (`wordSigningCost`) are preserved by `routeWordProgram` as
`ROMSignature.signingCost` budgets on `ForgerSpec`. -/
theorem isCostBounded_signing_routeWordProgram {Digest α : Type}
    (digestEncoding : Digest ↪ List Bool) {p : WordOracleComp Bool α} {qs : ℕ}
    (hp : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) wordSigningCost) p qs) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (signingCost (M := List Bool) (Query := List Bool)))
      (routeWordProgram digestEncoding p) qs := by
  refine isCostBounded_routeWordProgram digestEncoding (fun op word => ?_) hp
  cases op
  · dsimp only [wordQuery, wordSigningCost, signingCost]
    exact OracleComp.IsCostBounded.query
      (spec := ForgerSpec (List Bool) (List Bool) (List Bool) Digest) (.inl word)
  · dsimp only [wordQuery, wordSigningCost]
    rw [OracleComp.isCostBounded_map_iff]
    simpa [signingCost] using
      OracleComp.IsCostBounded.query
        (spec := ForgerSpec (List Bool) (List Bool) (List Bool) Digest)
        (cost := signingCost (M := List Bool) (Query := List Bool)) (.inr word)

/-- Hash-call budgets (`wordHashCost`) are preserved by `routeWordProgram` as
`ROMSignature.hashCost` budgets on `ForgerSpec`. -/
theorem isCostBounded_hash_routeWordProgram {Digest α : Type}
    (digestEncoding : Digest ↪ List Bool) {p : WordOracleComp Bool α} {qh : ℕ}
    (hp : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) wordHashCost) p qh) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (hashCost (M := List Bool) (Query := List Bool)))
      (routeWordProgram digestEncoding p) qh := by
  refine isCostBounded_routeWordProgram digestEncoding (fun op word => ?_) hp
  cases op
  · dsimp only [wordQuery, wordHashCost]
    simpa [hashCost] using
      OracleComp.IsCostBounded.query
        (spec := ForgerSpec (List Bool) (List Bool) (List Bool) Digest)
        (cost := hashCost (M := List Bool) (Query := List Bool)) (.inl word)
  · dsimp only [wordQuery, wordHashCost]
    rw [OracleComp.isCostBounded_map_iff]
    simpa [hashCost] using
      OracleComp.IsCostBounded.query
        (spec := ForgerSpec (List Bool) (List Bool) (List Bool) Digest)
        (cost := hashCost (M := List Bool) (Query := List Bool)) (.inr word)

/-- Total external query budgets are preserved by `routeWordProgram`. -/
theorem isQueryBounded_routeWordProgram {Digest α : Type}
    (digestEncoding : Digest ↪ List Bool) {p : WordOracleComp Bool α} {q : ℕ}
    (hp : p.IsQueryBounded q) :
    (routeWordProgram digestEncoding p).IsQueryBounded q :=
  isCostBounded_routeWordProgram digestEncoding (isQueryBounded_wordQuery digestEncoding) hp

/-! ### Concrete SUF-CMA → EUF-CMA reduction and key-bounded concrete resources -/

/-- **Concrete SUF-CMA implies concrete EUF-CMA** for any resource notion `Within` and bound `ε`. -/
theorem succWithin_wordEufCmaGame_of_wordSufCmaGame {Digest : ℕ → Type}
    [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)] {SK : Type} {Resource : Type*}
    {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
    {scheme : (n : ℕ) → Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n)}
    {Within : ℕ → Resource → (ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (h : Game.SuccWithin (fun forger n => wordSufCmaGame (digestEncoding n) (scheme n) (forger n))
      Within ε) :
    Game.SuccWithin (fun forger n => wordEufCmaGame (digestEncoding n) (scheme n) (forger n))
      Within ε := by
  refine (Game.SuccWithin.of_reduction h id (fun _ r => r) (fun _ _ => 1) (fun _ _ => 0)
    (fun _ _ _ hw => hw) fun n _ forger _ => ?_).mono fun _ _ => by simp
  rw [one_mul, add_zero]
  exact succProbability_wordEufCmaGame_le_wordSufCmaGame (digestEncoding n) (scheme n) (forger n)

/-- Concrete query resource for word-oracle forgers receiving a public key of bit length at most
`pkLen n`: every public key up to `pkLen n` induces at most `q` signing/hash calls. -/
def WithinKeyQueries (pkLen : ℕ → ℕ) (n q : ℕ)
    (forger : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)) : Prop :=
  ∀ pk, pk.length ≤ pkLen n → (forger n pk).IsQueryBounded q

/-- Concrete joint `(t, q)` time-and-query resource for word-oracle forgers on public keys up to
bit length `pkLen n`: halting oracle runtime at most `t` (`Game.WithinOracleTimeUpTo`) and at most
`q` oracle queries. -/
def WithinKeyTimeAndQueries (pkLen : ℕ → ℕ) (n : ℕ) (r : ℕ × ℕ)
    (forger : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)) : Prop :=
  Game.WithinOracleTimeUpTo (encProd encBits encBits) pkLen n r.1 forger ∧
    WithinKeyQueries pkLen n r.2 forger

private theorem exists_polynomiallyBounded_withinKeyTimeAndQueries {pkLen : ℕ → ℕ}
    (hpk : PolynomiallyBounded pkLen)
    {forger : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)}
    (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    ∃ r : ℕ → ℕ × ℕ,
      (PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2)) ∧
      ∀ n, WithinKeyTimeAndQueries pkLen n (r n) forger := by
  obtain ⟨t, htPoly, ht⟩ := isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp hforger
  obtain ⟨c, d, htle⟩ := htPoly.exists_le
  let bound : ℕ → ℕ := fun n => c * (n + pkLen n + 1) ^ d
  have hbound : PolynomiallyBounded bound := by
    dsimp only [bound]
    fun_prop
  refine ⟨fun n => (bound n, bound n), ⟨hbound, hbound⟩, fun n => ?_⟩
  have hlen : ∀ m ≤ pkLen n, t n m ≤ bound n := fun m hm =>
    (htle (n, m)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))
  exact ⟨⟨t, hlen, ht⟩, fun pk hpkLen =>
    (ht.isQueryBounded n pk).mono (hlen pk.length hpkLen)⟩

private theorem wordGame_indistinguishable_of_succWithin {pkLen : ℕ → ℕ}
    (hpk : PolynomiallyBounded pkLen)
    {game : (ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)) → ℕ → Game}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.SuccWithin game (WithinKeyTimeAndQueries pkLen) ε)
    (hneg : ∀ t q : ℕ → ℕ, PolynomiallyBounded t → PolynomiallyBounded q →
      Negligible fun n => ε n (t n, q n)) :
    Game.Indistinguishable game (fun _ _ => PMF.pure false)
      (IsOraclePPT (encProd encBits encBits)) := by
  refine Game.SuccWithin.indistinguishable_pure_false (Resource := ℕ × ℕ)
    (PolyResource := fun r =>
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
    h (fun forger hf => exists_polynomiallyBounded_withinKeyTimeAndQueries hpk hf) ?_
  rintro r ⟨ht, hq⟩
  exact hneg _ _ ht hq

/-- **Concrete `(t, q)` to asymptotic `EUFCMA` recovery** when public key lengths are polynomially
bounded by `pkLen`. -/
theorem eufCma_of_succWithin_withinKeyTimeAndQueries {Digest : ℕ → Type}
    [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)] {SK : Type}
    {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
    {scheme : (n : ℕ) → Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n)}
    {pkLen : ℕ → ℕ} (hpk : PolynomiallyBounded pkLen) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.SuccWithin (fun forger n => wordEufCmaGame (digestEncoding n) (scheme n) (forger n))
      (WithinKeyTimeAndQueries pkLen) ε)
    (hneg : ∀ t q : ℕ → ℕ, PolynomiallyBounded t → PolynomiallyBounded q →
      Negligible fun n => ε n (t n, q n)) :
    EUFCMA digestEncoding scheme :=
  wordGame_indistinguishable_of_succWithin hpk h hneg

/-- **Concrete `(t, q)` to asymptotic `SUFCMA` recovery** when public key lengths are polynomially
bounded by `pkLen`. -/
theorem sufCma_of_succWithin_withinKeyTimeAndQueries {Digest : ℕ → Type}
    [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)] {SK : Type}
    {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
    {scheme : (n : ℕ) → Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n)}
    {pkLen : ℕ → ℕ} (hpk : PolynomiallyBounded pkLen) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.SuccWithin (fun forger n => wordSufCmaGame (digestEncoding n) (scheme n) (forger n))
      (WithinKeyTimeAndQueries pkLen) ε)
    (hneg : ∀ t q : ℕ → ℕ, PolynomiallyBounded t → PolynomiallyBounded q →
      Negligible fun n => ε n (t n, q n)) :
    SUFCMA digestEncoding scheme :=
  wordGame_indistinguishable_of_succWithin hpk h hneg

/-- **Concrete `WithinKeyQueries` to asymptotic `EUFCMA` recovery.** -/
theorem eufCma_of_succWithin_withinKeyQueries {Digest : ℕ → Type}
    [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)] {SK : Type}
    {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
    {scheme : (n : ℕ) → Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n)}
    {pkLen : ℕ → ℕ} (hpk : PolynomiallyBounded pkLen) {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.SuccWithin (fun forger n => wordEufCmaGame (digestEncoding n) (scheme n) (forger n))
      (WithinKeyQueries pkLen) ε)
    (hneg : ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible fun n => ε n (q n)) :
    EUFCMA digestEncoding scheme :=
  eufCma_of_succWithin_withinKeyTimeAndQueries hpk
    (Game.SuccWithin.of_within h (fun _ r => r.2) fun _ _ _ hw => hw.2)
    fun _ q _ hq => hneg q hq

/-- **Concrete `WithinKeyQueries` to asymptotic `SUFCMA` recovery.** -/
theorem sufCma_of_succWithin_withinKeyQueries {Digest : ℕ → Type}
    [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)] {SK : Type}
    {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
    {scheme : (n : ℕ) → Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n)}
    {pkLen : ℕ → ℕ} (hpk : PolynomiallyBounded pkLen) {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.SuccWithin (fun forger n => wordSufCmaGame (digestEncoding n) (scheme n) (forger n))
      (WithinKeyQueries pkLen) ε)
    (hneg : ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible fun n => ε n (q n)) :
    SUFCMA digestEncoding scheme :=
  sufCma_of_succWithin_withinKeyTimeAndQueries hpk
    (Game.SuccWithin.of_within h (fun _ r => r.2) fun _ _ _ hw => hw.2)
    fun _ q _ hq => hneg q hq

/-! ### Typed `Forger.CallBounded` concrete-to-asymptotic bridges via `savedCoinForger` -/

/-- **Concrete typed `(signs, hashes)` `CallBounded` EUF-CMA security implies native `EUFCMA`**
via `savedCoinForger` whenever key generation produces polynomially bounded public keys and `ε` is
negligible along polynomial query schedules. -/
theorem eufCma_of_succWithin_callBounded {Digest : ℕ → Type}
    [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)]
    {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
    {scheme : (n : ℕ) → Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (Digest n)}
    {gen : ℕ → ProbComp (List Bool × List Bool)} {keyC keyD : ℕ}
    (hgen : ∀ n keys, keys ∈ (ProbComp.eval (gen n)).support →
      keys.1.length ≤ keyC * (n + 1) ^ keyD)
    (hscheme : ∀ n, (scheme n).keyGen = ProbComp.eval (gen n))
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hbound : ∀ n signs hashes
      (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (Digest n)),
      A.CallBounded signs hashes →
      Game.succProbability (eufCmaGame (scheme n) A) ≤ ε n (signs, hashes))
    (hneg : ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible fun n => ε n (q n, q n)) :
    EUFCMA digestEncoding scheme := by
  refine Game.Indistinguishable.of_negligible_succProbability fun forger hforger => ?_
  obtain ⟨k, Control, _, machine, c, d, _, hgame⟩ :=
    exists_eufCmaGame_savedCoinForger hgen hforger
  refine negligible_of_le
    (hneg _ (polynomiallyBounded_savedCoinBudget c d keyC keyD)) fun n => ?_
  obtain ⟨hcall, heq⟩ := hgame n (Digest n) (digestEncoding n) (scheme n) (hscheme n)
  rw [heq]
  exact hbound n _ _ _ hcall

/-- **Concrete typed `(signs, hashes)` `CallBounded` SUF-CMA security implies native `SUFCMA`**
via `savedCoinForger` whenever key generation produces polynomially bounded public keys and `ε` is
negligible along polynomial query schedules. -/
theorem sufCma_of_succWithin_callBounded {Digest : ℕ → Type}
    [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)]
    {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
    {scheme : (n : ℕ) → Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (Digest n)}
    {gen : ℕ → ProbComp (List Bool × List Bool)} {keyC keyD : ℕ}
    (hgen : ∀ n keys, keys ∈ (ProbComp.eval (gen n)).support →
      keys.1.length ≤ keyC * (n + 1) ^ keyD)
    (hscheme : ∀ n, (scheme n).keyGen = ProbComp.eval (gen n))
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hbound : ∀ n signs hashes
      (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (Digest n)),
      A.CallBounded signs hashes →
      Game.succProbability (sufCmaGame (scheme n) A) ≤ ε n (signs, hashes))
    (hneg : ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible fun n => ε n (q n, q n)) :
    SUFCMA digestEncoding scheme := by
  refine Game.Indistinguishable.of_negligible_succProbability fun forger hforger => ?_
  obtain ⟨k, Control, _, machine, c, d, _, hgame⟩ :=
    exists_sufCmaGame_savedCoinForger hgen hforger
  refine negligible_of_le
    (hneg _ (polynomiallyBounded_savedCoinBudget c d keyC keyD)) fun n => ?_
  obtain ⟨hcall, heq⟩ := hgame n (Digest n) (digestEncoding n) (scheme n) (hscheme n)
  rw [heq]
  exact hbound n _ _ _ hcall

/-! ### `1`-query SUF-CMA vs. EUF-CMA malleability separation -/

/-- A `1`-signing-query native word forger that queries `msg` on channel `false` (reading up to
`replyBound n` bits) and outputs `(msg, tweak pk sig)`. It always loses `wordEufCmaGame` while
winning `wordSufCmaGame` whenever `tweak` maps honest signatures to distinct valid signatures. -/
def tweakForger (replyBound : ℕ → ℕ) (tweak : List Bool → List Bool → List Bool)
    (msg : List Bool) : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool) :=
  fun n pk => do
    let sig ← List.take (replyBound n) <$> ProbOracleComp.query (false, msg)
    return (msg, tweak pk sig)

/-- `tweakForger` is uniform strict oracle PPT whenever `replyBound` and `tweak` are
polynomial-time computable. -/
theorem isOraclePPT_tweakForger {replyBound : ℕ → ℕ}
    (hbound : ComputableInPolyTime replyBound encUnary encUnary)
    {tweak : List Bool → List Bool → List Bool}
    (htweak : ComputableInPolyTime (fun p : List Bool × List Bool => tweak p.1 p.2)
      (encProd encBits encBits) encBits)
    (msg : List Bool) :
    IsOraclePPT (encProd encBits encBits) (tweakForger replyBound tweak msg) := by
  unfold tweakForger
  change IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits)
    fun p : ℕ × List Bool => do
      let sig ← List.take (replyBound p.1) <$> ProbOracleComp.query (false, msg)
      return (msg, tweak p.2 sig)
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  · exact ComputableInPolyTime.isOraclePPTOn (by fun_prop)

/-- `tweakForger` issues at most `1` oracle query on every public key. -/
theorem withinKeyQueries_tweakForger (pkLen : ℕ → ℕ) (replyBound : ℕ → ℕ)
    (tweak : List Bool → List Bool → List Bool) (msg : List Bool) (n : ℕ) :
    WithinKeyQueries pkLen n 1 (tweakForger replyBound tweak msg) := by
  intro pk _
  dsimp only [tweakForger]
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query _)).bind fun _ => .pure _ 0

private theorem run_logSigning_inl_nil {Digest : Type} (msg : List Bool) :
    (logSigning (M := List Bool) (Query := List Bool) (Sig := List Bool) (Digest := Digest)
      (.inl msg)).run [] =
      (ProbOracleComp.query (spec := ForgerSpec (List Bool) (List Bool) (List Bool) Digest)
        (.inl msg)) >>= fun sig => pure (sig, [(msg, sig)]) := rfl

/-- `tweakForger` never wins `wordEufCmaGame` because its output message `msg` was queried to the
signing oracle. -/
theorem wordEufCmaGame_tweakForger {Digest SK : Type} [Fintype Digest] [Nonempty Digest]
    (digestEncoding : Digest ↪ List Bool)
    (scheme : Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (replyBound : ℕ → ℕ) (tweak : List Bool → List Bool → List Bool) (msg : List Bool) (n : ℕ) :
    wordEufCmaGame digestEncoding scheme (tweakForger replyBound tweak msg n) = PMF.pure false := by
  unfold wordEufCmaGame worldGame
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ _ => ?_
  rw [eval_world_worldRealize]
  simp only [routeWordProgram, tweakForger, runLoggedForger, liftOracleForger,
    wordQuery, ProbOracleComp.query, OracleComp.sumHandler, interp_norm, pmf_norm]
  rw [run_logSigning_inl_nil]
  simp only [runWith_norm, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    forgerWorldImpl, OracleComp.sumHandler, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
  simp only [List.map_cons, List.map_nil, List.contains_eq_mem, List.mem_singleton,
    decide_true, Bool.not_true, Bool.and_false]

/-- Whenever `tweak` transforms honest signatures on `msg` into distinct valid signatures,
`tweakForger` wins `wordSufCmaGame` with probability `1`. -/
theorem wordSufCmaGame_tweakForger_eq_one {Digest SK : Type} [Fintype Digest] [Nonempty Digest]
    (digestEncoding : Digest ↪ List Bool)
    (scheme : Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (replyBound : ℕ → ℕ) (tweak : List Bool → List Bool → List Bool) (msg : List Bool) (n : ℕ)
    (hlen : ∀ keys ∈ scheme.keyGen.support, ∀ r ∈ (scheme.signCoins keys.2 msg).support,
      ∀ cache, ∀ out ∈ ((OracleComp.interpret (oracle Digest)
        (scheme.sign keys.2 msg r)).run cache).support, out.1.length ≤ replyBound n)
    (hne : ∀ keys ∈ scheme.keyGen.support, ∀ r ∈ (scheme.signCoins keys.2 msg).support,
      ∀ cache, ∀ out ∈ ((OracleComp.interpret (oracle Digest)
        (scheme.sign keys.2 msg r)).run cache).support, tweak keys.1 out.1 ≠ out.1)
    (hverify : ∀ keys ∈ scheme.keyGen.support, ∀ r ∈ (scheme.signCoins keys.2 msg).support,
      ∀ cache, ∀ out ∈ ((OracleComp.interpret (oracle Digest)
        (scheme.sign keys.2 msg r)).run cache).support,
        ∀ ver ∈ ((OracleComp.interpret (oracle Digest)
          (scheme.verify keys.1 msg (tweak keys.1 out.1))).run out.2).support, ver.1 = true) :
    wordSufCmaGame digestEncoding scheme (tweakForger replyBound tweak msg n) = PMF.pure true := by
  unfold wordSufCmaGame worldGame
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ hkeys => ?_
  rw [eval_world_worldRealize]
  simp only [routeWordProgram, tweakForger, runLoggedForger, liftOracleForger,
    wordQuery, ProbOracleComp.query, OracleComp.sumHandler, interp_norm, pmf_norm]
  rw [run_logSigning_inl_nil]
  simp only [runWith_norm, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    forgerWorldImpl, OracleComp.sumHandler, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun r hr => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
  have htake : out.1.take (replyBound n) = out.1 :=
    List.take_of_length_le (hlen _ hkeys r hr [] out hout)
  have hneq : tweak pk (out.1.take (replyBound n)) ≠ out.1 := by
    simpa [htake] using hne _ hkeys r hr [] out hout
  refine PMF.bind_eq_pure_of_forall_mem_support fun ver hver => ?_
  have hv := hverify _ hkeys r hr [] out hout ver (by simpa [htake] using hver)
  simp [hv, hneq, List.contains_eq_mem]

/-- Any malleable signature family admitting a polynomial-time signature tweak refutes concrete
`WithinKeyQueries` SUF-CMA bounds `< 1` at `1 ≤ q` while `tweakForger` still has success
probability `0` in `wordEufCmaGame`. -/
theorem not_succWithin_wordSufCmaGame_of_malleable {Digest : ℕ → Type}
    [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)] {SK : Type}
    {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
    {scheme : (n : ℕ) → Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n)}
    (pkLen replyBound : ℕ → ℕ) (tweak : List Bool → List Bool → List Bool) (msg : List Bool)
    {ε : ℕ → ℕ → ℝ≥0}
    (hwitness : ∃ n q, 1 ≤ q ∧ ε n q < 1 ∧
      (∀ keys ∈ (scheme n).keyGen.support, ∀ r ∈ ((scheme n).signCoins keys.2 msg).support,
        ∀ cache, ∀ out ∈ ((OracleComp.interpret (oracle (Digest n))
          ((scheme n).sign keys.2 msg r)).run cache).support,
          out.1.length ≤ replyBound n ∧ tweak keys.1 out.1 ≠ out.1 ∧
          ∀ ver ∈ ((OracleComp.interpret (oracle (Digest n))
            ((scheme n).verify keys.1 msg (tweak keys.1 out.1))).run out.2).support,
            ver.1 = true)) :
    ¬ Game.SuccWithin (fun forger n => wordSufCmaGame (digestEncoding n) (scheme n) (forger n))
      (WithinKeyQueries pkLen) ε := by
  intro hsec
  obtain ⟨n, q, hq, hlt, hm⟩ := hwitness
  have htrue : wordSufCmaGame (digestEncoding n) (scheme n)
      (tweakForger replyBound tweak msg n) = PMF.pure true :=
    wordSufCmaGame_tweakForger_eq_one (digestEncoding n) (scheme n) replyBound tweak msg n
      (fun keys hk r hr cache out ho => (hm keys hk r hr cache out ho).1)
      (fun keys hk r hr cache out ho => (hm keys hk r hr cache out ho).2.1)
      (fun keys hk r hr cache out ho => (hm keys hk r hr cache out ho).2.2)
  have hw : WithinKeyQueries pkLen n q (tweakForger replyBound tweak msg) :=
    fun pk hpkLen => (withinKeyQueries_tweakForger pkLen replyBound tweak msg n pk hpkLen).mono hq
  have hle := hsec n q (tweakForger replyBound tweak msg) hw
  have hsucc : Game.succProbability
      (wordSufCmaGame (digestEncoding n) (scheme n) (tweakForger replyBound tweak msg n)) = 1 := by
    simp [Game.succProbability, htrue]
  rw [hsucc] at hle
  exact (not_le_of_gt hlt) hle

end Cslib.Crypto.Protocols.ROMSignature
