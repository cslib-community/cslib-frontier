/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.HashAndSign
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete `(t, q, ε)` security of hash-and-sign signatures

Instantiates `CslibFrontier.Crypto.Game.Concrete` for the collision-resistant hash-and-sign
paradigm (`CslibFrontier.Crypto.Computational.HashAndSign`, [KatzLindell2020], Construction 13.3
and Theorem 13.4) without modifying existing files.

The reduction splits EUF-CMA forging against `HashAndSign.scheme S H hH hlen` into two concrete
terms:
1. EUF-CMA forging against the fixed-length base `SignatureScheme` `S` via `baseForger`, which
   preserves the external signing-query budget **exactly** (`q ↦ q`, zero query blowup,
   `isQueryBounded_baseForger`); and
2. collision-finding against the hash family `H` via `collisionFinder` on `n`-bit hash keys
   (`Game.WithinTimeUpTo (encProd encBits encBits) id`).

Every auxiliary-input length bound is parameterized explicitly (`pkLen : ℕ → ℕ` for base public
keys and `hashKeyLen pkLen n = 2 * pkLen n + n + 1` for packed keys `(pk₀, s)` with `|s| = n`),
with no hardcoded-`0` length bounds.

## Main definitions

* `Cslib.Crypto.HashAndSign.hashKeyLen`: bit-length bound `2 * pkLen n + n + 1` for packed
  hash-and-sign public keys `encProd encBits encBits (pk₀, s)` with `pk₀.length ≤ pkLen n` and
  `s.length = n`.
* `Cslib.Crypto.HashAndSign.WithinForgerQueriesUpTo`: concrete signing-query budget on all public
  keys of length `≤ auxLen n`.
* `Cslib.Crypto.HashAndSign.WithinForgerTimeAndQueriesUpTo`: concrete `(t, q)` multi-tape oracle
  TM step budget and signing-query budget on all public keys of length `≤ auxLen n`.

## Main results

* `Cslib.Crypto.HashAndSign.isQueryBounded_baseForger`,
  `Cslib.Crypto.HashAndSign.withinForgerQueriesUpTo_baseForger`,
  `Cslib.Crypto.HashAndSign.isQueryBounded_fixedCollisionForger`: exact factor-`1` query
  preservation for `baseForger` and `1`-query bound for `fixedCollisionForger`.
* `Cslib.Crypto.HashAndSign.exists_withinForgerTimeAndQueriesUpTo_baseForger`,
  `Cslib.Crypto.HashAndSign.exists_withinTimeUpTo_collisionFinder`: concrete polynomial halting-
  time and query schedules for both reductions of Theorem 13.4.
* `Cslib.Crypto.HashAndSign.succWithin_eufCmaGame_of_queries`,
  `Cslib.Crypto.HashAndSign.indistinguishableWithin_eufCmaGame_of_queries`: concrete query-bounded
  `Game.SuccWithin` and `Game.IndistinguishableWithin` bounds with sharp `ε_Sig n q + ε_CR n ()`.
* `Cslib.Crypto.HashAndSign.succProbability_eufCmaGame_le_of_concrete`,
  `Cslib.Crypto.HashAndSign.succProbability_eufCmaGame_le_of_indistinguishableWithin`: concrete
  `(t, q, ε)` EUF-CMA reduction yielding sharp
  `ε_Sig n (T_base n (pkLen n), q) + ε_CR n (T_cr n n)`.
* `Cslib.Crypto.HashAndSign.not_succWithin_eufCmaGame_of_collision`,
  `Cslib.Crypto.HashAndSign.not_indistinguishableWithin_eufCmaGame_of_collision`: concrete
  refutations at `q ≥ 1` and `ε < 1` under key-independent hash collisions.
* `Cslib.Crypto.HashAndSign.eufCMA_of_succWithin`,
  `Cslib.Crypto.HashAndSign.collisionResistant_of_succWithin`,
  `Cslib.Crypto.HashAndSign.wordEUFCMA_hashAndSign_of_concrete`,
  `Cslib.Crypto.HashAndSign.wordEUFCMA_hashAndSign_of_indistinguishableWithin`: concrete-to-
  asymptotic recovery of `SignatureScheme.EUFCMA`, `CollisionResistant`, and
  `WordSignatureScheme.EUFCMA`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 13.3 (Construction 13.3 and Theorem 13.4, pp. 467–468).
-/

public section

namespace Cslib.Crypto.HashAndSign

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete resource predicates and packed-key length bound -/

/-- Bit-length upper bound `2 * pkLen n + n + 1` for a packed hash-and-sign public key
`encProd encBits encBits (pk₀, s)` whenever `pk₀.length ≤ pkLen n` and `s.length = n`. -/
@[expose] def hashKeyLen (pkLen : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * pkLen n + n + 1

/-- `hashKeyLen` preserves polynomial boundedness. -/
theorem polynomiallyBounded_hashKeyLen {pkLen : ℕ → ℕ} (hpk : PolynomiallyBounded pkLen) :
    PolynomiallyBounded (hashKeyLen pkLen) :=
  (((PolynomiallyBounded.const 2).mul hpk).add .id).add (.const 1)

/-- Concrete signing-query predicate for a `Forger`: at parameter `n`, on every auxiliary public-key
word of length `≤ auxLen n`, the forger makes at most `q` signing-oracle queries on every path. -/
@[expose] def WithinForgerQueriesUpTo (auxLen : ℕ → ℕ) (n q : ℕ) (adversary : Forger) : Prop :=
  ∀ aux : List Bool, aux.length ≤ auxLen n → (adversary n aux).IsQueryBounded q

/-- Joint concrete `(t, q)` resource predicate for a `Forger`: at parameter `n`, on every auxiliary
public-key word of length `≤ auxLen n`, the forger is realized by a uniform halting oracle machine
within `t` steps (`Game.WithinOracleTimeUpTo`) and issues at most `q` signing-oracle queries. -/
@[expose] def WithinForgerTimeAndQueriesUpTo (auxLen : ℕ → ℕ) (n : ℕ) (r : ℕ × ℕ)
    (adversary : Forger) : Prop :=
  Game.WithinOracleTimeUpTo (encProd encBits encBits) auxLen n r.1 adversary ∧
    WithinForgerQueriesUpTo auxLen n r.2 adversary

/-! ### Exact query preservation of `baseForger` and `fixedCollisionForger` -/

/-- Each invocation of `hashSigningHandler` issues at most `1` external signing query. -/
theorem isQueryBounded_hashSigningHandler (H : List Bool → List Bool → List Bool)
    (s : List Bool) (b : ℕ) (request : Unit × List Bool) (st : Unit) :
    ((hashSigningHandler H s b request).run st).IsQueryBounded 1 := by
  unfold hashSigningHandler
  change ProbOracleComp.IsQueryBounded
    (do
      let sig ← List.take b <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), H s request.2)
      return (sig, ())) 1
  have hq : (List.take b <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), H s request.2)).IsQueryBounded 1 := by
    simpa [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff] using
      ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), H s request.2)
  simpa using hq.bind fun sig => OracleComp.IsCostBounded.pure (sig, ()) 0

private lemma isQueryBounded_bind_sample_of_support {α β : Type} {p : ProbComp α}
    {f : α → WordOracleComp Unit β} {q : ℕ}
    (hf : ∀ a ∈ (ProbComp.eval p).support, (f a).IsQueryBounded q) :
    (ProbOracleComp.sample p >>= f).IsQueryBounded q := by
  induction p using OracleComp.induction with
  | pure a =>
    simpa [ProbOracleComp.sample] using hf a (by simp)
  | query_bind k cont ih =>
    have hq : ProbOracleComp.sample (spec := fun _ : Unit × List Bool => List Bool)
        (OracleComp.query k) = OracleComp.query (Sum.inl k) :=
      OracleComp.substitute_query _ _
    rw [ProbOracleComp.sample_freeMBind, hq]
    have hstep : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
        ((OracleComp.query (Sum.inl k) >>= fun a => ProbOracleComp.sample (cont a)) >>= f)
        (0 + q) := by
      rw [bind_assoc]
      exact (OracleComp.IsCostBounded.query (Sum.inl k)).bind fun a =>
        ih a fun x hx => hf x (by
          change x ∈ (ProbComp.eval (OracleComp.query k >>= cont)).support
          simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff]
          exact ⟨a, by simp [ProbComp.eval, OracleComp.evalWith_query, ProbComp.unifOracle], hx⟩)
    simpa using hstep

/-- **Exact factor-`1` query preservation of `baseForger`**: if `adversary n ⟨pk₀, s⟩` issues at
most `q` signing queries for every `n`-bit hash key `s`, then `baseForger H bound adversary n pk₀`
issues at most `q` signing queries to the base signature scheme. -/
theorem isQueryBounded_baseForger (H : List Bool → List Bool → List Bool)
    (bound : ℕ → ℕ) (adversary : Forger) {n q : ℕ} {pk₀ : List Bool}
    (hQ : ∀ s : List Bool, s.length = n →
      (adversary n (encProd encBits encBits (pk₀, s))).IsQueryBounded q) :
    (baseForger H bound adversary n pk₀).IsQueryBounded q := by
  unfold baseForger
  refine isQueryBounded_bind_sample_of_support fun s hsMem => ?_
  have hsLen : s.length = n := by
    have hsup : s ∈ (BitString.uniformList n).support := by
      rwa [← BitString.eval_sampleList]
    exact BitString.length_of_mem_support_uniformList hsup
  have hrun := ProbOracleComp.IsCostBounded.run_interpret
    (fun req st => isQueryBounded_hashSigningHandler H s (bound n) req st)
    (hQ s hsLen) ()
  simpa using hrun.bind fun out => OracleComp.IsCostBounded.pure (H s out.1.1, out.1.2) 0

/-- `baseForger` preserves `WithinForgerQueriesUpTo` from `hashKeyLen pkLen` down to `pkLen` with
zero query blowup (`q ↦ q`). -/
theorem withinForgerQueriesUpTo_baseForger (H : List Bool → List Bool → List Bool)
    (bound : ℕ → ℕ) {pkLen : ℕ → ℕ} {n q : ℕ} {adversary : Forger}
    (hQ : WithinForgerQueriesUpTo (hashKeyLen pkLen) n q adversary) :
    WithinForgerQueriesUpTo pkLen n q (baseForger H bound adversary) := by
  intro pk₀ hpk
  refine isQueryBounded_baseForger H bound adversary fun s hs => hQ _ ?_
  rw [length_encProd, encBits_apply, encBits_apply, hs]
  dsimp only [hashKeyLen]
  omega

/-- `fixedCollisionForger` makes at most `1` signing query on every input. -/
theorem isQueryBounded_fixedCollisionForger (bound : ℕ → ℕ) (m₀ m₁ : List Bool)
    (n : ℕ) (pk : List Bool) :
    (fixedCollisionForger bound m₀ m₁ n pk).IsQueryBounded 1 := by
  unfold fixedCollisionForger
  have hq : (List.take (bound n) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), m₀)).IsQueryBounded 1 := by
    simpa [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff] using
      ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool) ((), m₀)
  simpa using hq.bind fun sig => OracleComp.IsCostBounded.pure (m₁, sig) 0

/-! ### Concrete polynomial time-and-query schedules for `baseForger` and `collisionFinder` -/

/-- Extract an explicit polynomially bounded halting oracle-time schedule witnessing
`WithinForgerTimeAndQueriesUpTo pkLen` for `baseForger H bound adversary`, preserving any query
budget `q` of `adversary` verbatim (`q ↦ q`). -/
theorem exists_withinForgerTimeAndQueriesUpTo_baseForger
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ} (hboundPoly : ComputableInPolyTime bound encUnary encUnary)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ T_base : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T_base) ∧
      ComputesOracleInTime (encProd encBits encBits) T_base (baseForger H bound adversary) ∧
      ∀ (pkLen : ℕ → ℕ) (n q : ℕ),
        WithinForgerQueriesUpTo (hashKeyLen pkLen) n q adversary →
        WithinForgerTimeAndQueriesUpTo pkLen n (T_base n (pkLen n), q)
          (baseForger H bound adversary) := by
  obtain ⟨T₀, hT₀pb, hT₀⟩ := isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp
    (isOraclePPT_baseForger H hH hboundPoly hadversary)
  obtain ⟨c, d, hle⟩ := hT₀pb.exists_le
  let T_base : ℕ → ℕ → ℕ := fun n m => c * (n + m + 1) ^ d
  have hcomp : ComputesOracleInTime (encProd encBits encBits) T_base
      (baseForger H bound adversary) :=
    hT₀.mono fun n m => hle (n, m)
  refine ⟨T_base, PolyBounded.of_forall_le c d (fun _ => le_rfl), hcomp,
    fun pkLen n q hQ => ⟨⟨T_base, fun m hm => ?_, hcomp⟩,
      withinForgerQueriesUpTo_baseForger H bound hQ⟩⟩
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)

/-- Extract an explicit polynomially bounded halting schedule witnessing
`Game.WithinTimeUpTo (encProd encBits encBits) id` for `collisionFinder S H hH hlen adversary`. -/
theorem exists_withinTimeUpTo_collisionFinder
    (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ T_cr : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T_cr) ∧
      ComputesInTime (encProd encBits encBits) T_cr (collisionFinder S H hH hlen adversary) ∧
      ∀ n, Game.WithinTimeUpTo (encProd encBits encBits) id n (T_cr n n)
        (collisionFinder S H hH hlen adversary) := by
  obtain ⟨T₀, hT₀pb, hT₀⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp
    (isPPT_collisionFinder S H hH hlen hadversary)
  obtain ⟨c, d, hle⟩ := hT₀pb.exists_le
  let T_cr : ℕ → ℕ → ℕ := fun n m => c * (n + m + 1) ^ d
  have hcomp : ComputesInTime (encProd encBits encBits) T_cr
      (collisionFinder S H hH hlen adversary) :=
    hT₀.mono fun n m => hle (n, m)
  refine ⟨T_cr, PolyBounded.of_forall_le c d (fun _ => le_rfl), hcomp,
    fun n => ⟨T_cr, fun m hm => ?_, hcomp⟩⟩
  dsimp only [id] at hm
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)

/-! ### Sharp concrete EUF-CMA reductions (`Game.SuccWithin` and `Game.IndistinguishableWithin`) -/

/-- **Concrete query-bounded EUF-CMA reduction (`Game.SuccWithin`)** ([KatzLindell2020],
Theorem 13.4): concrete query-bounded base EUF-CMA (`ε_Sig`) and unconditional concrete collision
resistance (`ε_CR`) imply concrete query-bounded EUF-CMA of `scheme S H hH hlen` with sharp bound
`ε_Sig n q + ε_CR n ()` and exact factor-`1` query transfer (`q ↦ q`). -/
theorem succWithin_eufCmaGame_of_queries
    (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {bound : ℕ → ℕ}
    (hbound : ∀ n : ℕ, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg : List Bool, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {pkLen : ℕ → ℕ} {ε_Sig : ℕ → ℕ → ℝ≥0} {ε_CR : ℕ → Unit → ℝ≥0}
    (hSig : Game.SuccWithin (fun a n => ProbComp.eval (S.eufCmaGame a n))
      (WithinForgerQueriesUpTo pkLen) ε_Sig)
    (hCR : Game.SuccWithin (fun a n => ProbComp.eval (collisionGame H (fun _ _ => true) a n))
      (fun (_ : ℕ) (_ : Unit) (_ : CollisionFinder) => True) ε_CR) :
    Game.SuccWithin (fun a n => ProbComp.eval ((scheme S H hH hlen).eufCmaGame a n))
      (WithinForgerQueriesUpTo (hashKeyLen pkLen)) (fun n q => ε_Sig n q + ε_CR n ()) := by
  intro n q adversary hQ
  refine (succProbability_eufCmaGame_le S H hH hlen hbound adversary n).trans ?_
  exact add_le_add
    (hSig n q (baseForger H bound adversary) (withinForgerQueriesUpTo_baseForger H bound hQ))
    (hCR n () (collisionFinder S H hH hlen adversary) trivial)

/-- **`Game.IndistinguishableWithin` presentation of concrete query-bounded EUF-CMA** for
`HashAndSign.scheme S H hH hlen`. -/
theorem indistinguishableWithin_eufCmaGame_of_queries
    (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {bound : ℕ → ℕ}
    (hbound : ∀ n : ℕ, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg : List Bool, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {pkLen : ℕ → ℕ} {ε_Sig : ℕ → ℕ → ℝ≥0} {ε_CR : ℕ → Unit → ℝ≥0}
    (hSig : Game.IndistinguishableWithin (fun a n => ProbComp.eval (S.eufCmaGame a n))
      (fun _ _ => PMF.pure false) (WithinForgerQueriesUpTo pkLen) ε_Sig)
    (hCR : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (collisionGame H (fun _ _ => true) a n))
      (fun _ _ => PMF.pure false) (fun (_ : ℕ) (_ : Unit) (_ : CollisionFinder) => True) ε_CR) :
    Game.IndistinguishableWithin
      (fun a n => ProbComp.eval ((scheme S H hH hlen).eufCmaGame a n))
      (fun _ _ => PMF.pure false)
      (WithinForgerQueriesUpTo (hashKeyLen pkLen)) (fun n q => ε_Sig n q + ε_CR n ()) :=
  (Game.indistinguishableWithin_pure_false_iff _ _ _).mpr <|
    succWithin_eufCmaGame_of_queries S H hH hlen hbound
      ((Game.indistinguishableWithin_pure_false_iff _ _ _).mp hSig)
      ((Game.indistinguishableWithin_pure_false_iff _ _ _).mp hCR)

/-- **Concrete `(t, q, ε)` EUF-CMA reduction** ([KatzLindell2020], Theorem 13.4): given concrete
`(t, q, ε_Sig)` base-signature EUF-CMA (`WithinForgerTimeAndQueriesUpTo pkLen`) and concrete
`(t, ε_CR)` collision resistance (`Game.WithinTimeUpTo (encProd encBits encBits) id`), every
strict oracle-PPT forger admits explicit polynomially bounded halting schedules `T_base` and `T_cr`
such that for every parameter `n` and signing-query budget `q`, its forging probability against
`HashAndSign.scheme S H hH hlen` is at most
`ε_Sig n (T_base n (pkLen n), q) + ε_CR n (T_cr n n)`. -/
theorem succProbability_eufCmaGame_le_of_concrete
    (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {bound : ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime bound encUnary encUnary)
    (hbound : ∀ n : ℕ, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg : List Bool, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {pkLen : ℕ → ℕ} {ε_Sig : ℕ → ℕ × ℕ → ℝ≥0} {ε_CR : ℕ → ℕ → ℝ≥0}
    (hSig : Game.SuccWithin (fun a n => ProbComp.eval (S.eufCmaGame a n))
      (WithinForgerTimeAndQueriesUpTo pkLen) ε_Sig)
    (hCR : Game.SuccWithin (fun a n => ProbComp.eval (collisionGame H (fun _ _ => true) a n))
      (Game.WithinTimeUpTo (encProd encBits encBits) id) ε_CR)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ T_base T_cr : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T_base) ∧
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T_cr) ∧
      ∀ n q, WithinForgerQueriesUpTo (hashKeyLen pkLen) n q adversary →
        Game.succProbability (ProbComp.eval ((scheme S H hH hlen).eufCmaGame adversary n)) ≤
          ε_Sig n (T_base n (pkLen n), q) + ε_CR n (T_cr n n) := by
  obtain ⟨T_base, hTbPb, _, hTbWithin⟩ :=
    exists_withinForgerTimeAndQueriesUpTo_baseForger H hH hboundPoly hadversary
  obtain ⟨T_cr, hTcrPb, _, hTcrWithin⟩ :=
    exists_withinTimeUpTo_collisionFinder S H hH hlen hadversary
  refine ⟨T_base, T_cr, hTbPb, hTcrPb, fun n q hQ => ?_⟩
  refine (succProbability_eufCmaGame_le S H hH hlen hbound adversary n).trans ?_
  exact add_le_add
    (hSig n (T_base n (pkLen n), q) (baseForger H bound adversary) (hTbWithin pkLen n q hQ))
    (hCR n (T_cr n n) (collisionFinder S H hH hlen adversary) (hTcrWithin n))

/-- **`Game.IndistinguishableWithin` presentation of the concrete `(t, q, ε)` EUF-CMA reduction**:
accepts concrete base EUF-CMA and collision resistance directly in `Game.IndistinguishableWithin`
form. -/
theorem succProbability_eufCmaGame_le_of_indistinguishableWithin
    (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {bound : ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime bound encUnary encUnary)
    (hbound : ∀ n : ℕ, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg : List Bool, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {pkLen : ℕ → ℕ} {ε_Sig : ℕ → ℕ × ℕ → ℝ≥0} {ε_CR : ℕ → ℕ → ℝ≥0}
    (hSig : Game.IndistinguishableWithin (fun a n => ProbComp.eval (S.eufCmaGame a n))
      (fun _ _ => PMF.pure false) (WithinForgerTimeAndQueriesUpTo pkLen) ε_Sig)
    (hCR : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (collisionGame H (fun _ _ => true) a n))
      (fun _ _ => PMF.pure false) (Game.WithinTimeUpTo (encProd encBits encBits) id) ε_CR)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ T_base T_cr : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T_base) ∧
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T_cr) ∧
      ∀ n q, WithinForgerQueriesUpTo (hashKeyLen pkLen) n q adversary →
        Game.succProbability (ProbComp.eval ((scheme S H hH hlen).eufCmaGame adversary n)) ≤
          ε_Sig n (T_base n (pkLen n), q) + ε_CR n (T_cr n n) :=
  succProbability_eufCmaGame_le_of_concrete S H hH hlen hboundPoly hbound
    ((Game.indistinguishableWithin_pure_false_iff _ _ _).mp hSig)
    ((Game.indistinguishableWithin_pure_false_iff _ _ _).mp hCR) hadversary

/-! ### Concrete refutation under key-independent hash collisions -/

/-- **Concrete refutation (`Game.SuccWithin`)**: if `m₁ ≠ m₀` collide under every hash key
(`∀ s, H s m₀ = H s m₁`), then no query-bounded `Game.SuccWithin` bound can hold with `ε n q < 1`
at any `q ≥ 1`. -/
theorem not_succWithin_eufCmaGame_of_collision
    (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {m₀ m₁ : List Bool} (hne : m₁ ≠ m₀) (hcoll : ∀ s, H s m₀ = H s m₁)
    {auxLen : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0} {n q : ℕ} (hq : 1 ≤ q) (hε : ε n q < 1) :
    ¬ Game.SuccWithin (fun a n => ProbComp.eval ((scheme S H hH hlen).eufCmaGame a n))
        (WithinForgerQueriesUpTo auxLen) ε := by
  intro hsucc
  obtain ⟨bound, _, hbound_le⟩ := S.exists_sign_length_bound_of_length_eq
  have hw : WithinForgerQueriesUpTo auxLen n q (fixedCollisionForger bound m₀ m₁) :=
    fun pk _ => (isQueryBounded_fixedCollisionForger bound m₀ m₁ n pk).mono hq
  have hle := hsucc n q (fixedCollisionForger bound m₀ m₁) hw
  rw [succProbability_eufCmaGame_fixedCollisionForger S H hH hlen hbound_le hne hcoll n] at hle
  exact not_lt_of_ge hle hε

/-- **Concrete refutation (`Game.IndistinguishableWithin`)**: key-independent collisions refute
any `Game.IndistinguishableWithin` query bound with `ε n q < 1` at `q ≥ 1`. -/
theorem not_indistinguishableWithin_eufCmaGame_of_collision
    (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {m₀ m₁ : List Bool} (hne : m₁ ≠ m₀) (hcoll : ∀ s, H s m₀ = H s m₁)
    {auxLen : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0} {n q : ℕ} (hq : 1 ≤ q) (hε : ε n q < 1) :
    ¬ Game.IndistinguishableWithin
        (fun a n => ProbComp.eval ((scheme S H hH hlen).eufCmaGame a n))
        (fun _ _ => PMF.pure false) (WithinForgerQueriesUpTo auxLen) ε := fun hind =>
  not_succWithin_eufCmaGame_of_collision S H hH hlen hne hcoll hq hε
    ((Game.indistinguishableWithin_pure_false_iff _ _ _).mp hind)

/-! ### Concrete-to-asymptotic recovery bridges -/

/-- Recover asymptotic `SignatureScheme.EUFCMA` from concrete `WithinForgerTimeAndQueriesUpTo`
security along any polynomially bounded `pkLen`. -/
theorem eufCMA_of_succWithin {S : SignatureScheme}
    {pkLen : ℕ → ℕ} (hpk : PolynomiallyBounded pkLen) {ε_Sig : ℕ → ℕ × ℕ → ℝ≥0}
    (hSig : Game.SuccWithin (fun a n => ProbComp.eval (S.eufCmaGame a n))
      (WithinForgerTimeAndQueriesUpTo pkLen) ε_Sig)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => ε_Sig n (T n, Q n)) :
    S.EUFCMA := by
  apply SignatureScheme.EUFCMA.of_negligible
  intro adversary hadversary
  obtain ⟨T₀, Q₀, hT₀, hQ₀, hcomp, hqueries⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTimeAndQueries.mp hadversary
  obtain ⟨ct, dt, hlet⟩ := hT₀.exists_le
  obtain ⟨cq, dq, hleq⟩ := hQ₀.exists_le
  let T : ℕ → ℕ := fun n => ct * (n + pkLen n + 1) ^ dt
  let Q : ℕ → ℕ := fun n => cq * (n + pkLen n + 1) ^ dq
  have hT : PolynomiallyBounded T :=
    (PolynomiallyBounded.const ct).mul (((PolynomiallyBounded.id.add hpk).add (.const 1)).pow dt)
  have hQ : PolynomiallyBounded Q :=
    (PolynomiallyBounded.const cq).mul (((PolynomiallyBounded.id.add hpk).add (.const 1)).pow dq)
  refine negligible_of_le (hneg T Q hT hQ) fun n => hSig n (T n, Q n) adversary ⟨?_, ?_⟩
  · refine ⟨T₀, fun m hm => ?_, hcomp⟩
    exact (hlet (n, m)).trans (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega) dt))
  · intro aux haux
    exact (hqueries n aux).mono
      ((hleq (n, aux.length)).trans (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq)))

/-- Recover asymptotic `CollisionResistant H` from concrete
`Game.WithinTimeUpTo (encProd encBits encBits) id` security. -/
theorem collisionResistant_of_succWithin {H : List Bool → List Bool → List Bool}
    {ε_CR : ℕ → ℕ → ℝ≥0}
    (hCR : Game.SuccWithin (fun a n => ProbComp.eval (collisionGame H (fun _ _ => true) a n))
      (Game.WithinTimeUpTo (encProd encBits encBits) id) ε_CR)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => ε_CR n (T n)) :
    CollisionResistant H := by
  apply CollisionResistantOn.of_negligible
  intro finder hfinder
  have hind := Game.Indistinguishable.of_timeBounded_upTo id .id ε_CR
    ((Game.indistinguishableWithin_pure_false_iff _ _ _).mpr hCR) hneg
  exact Game.Indistinguishable.negligible_succProbability hind finder hfinder

/-- **Asymptotic Theorem 13.4 from concrete `(t, q, ε)` assumptions** ([KatzLindell2020],
Theorem 13.4): concrete `WithinForgerTimeAndQueriesUpTo pkLen` base EUF-CMA and concrete
`WithinTimeUpTo id` collision resistance directly recover `(scheme S H hH hlen).EUFCMA` via the
concrete reduction `succProbability_eufCmaGame_le_of_concrete`. -/
theorem wordEUFCMA_hashAndSign_of_concrete
    {S : SignatureScheme} {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {pkLen : ℕ → ℕ} (hpk : PolynomiallyBounded pkLen)
    {ε_Sig : ℕ → ℕ × ℕ → ℝ≥0} {ε_CR : ℕ → ℕ → ℝ≥0}
    (hSig : Game.SuccWithin (fun a n => ProbComp.eval (S.eufCmaGame a n))
      (WithinForgerTimeAndQueriesUpTo pkLen) ε_Sig)
    (hnegSig : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => ε_Sig n (T n, Q n))
    (hCR : Game.SuccWithin (fun a n => ProbComp.eval (collisionGame H (fun _ _ => true) a n))
      (Game.WithinTimeUpTo (encProd encBits encBits) id) ε_CR)
    (hnegCR : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => ε_CR n (T n)) :
    (scheme S H hH hlen).EUFCMA := by
  obtain ⟨bound, hboundPoly, hbound_le⟩ := S.exists_sign_length_bound_of_length_eq
  apply WordSignatureScheme.EUFCMA.of_negligible
  intro adversary hadversary
  obtain ⟨T_base, T_cr, hTbPb, hTcrPb, hconc⟩ :=
    succProbability_eufCmaGame_le_of_concrete S H hH hlen hboundPoly hbound_le hSig hCR hadversary
  obtain ⟨cq, dq, hQ₀⟩ := hadversary.query_bounds
  let Q : ℕ → ℕ := fun n => cq * (n + hashKeyLen pkLen n + 2) ^ dq
  have hQpb : PolynomiallyBounded Q :=
    (PolynomiallyBounded.const cq).mul
      (((PolynomiallyBounded.id.add (polynomiallyBounded_hashKeyLen hpk)).add (.const 2)).pow dq)
  obtain ⟨cb, db, hleb⟩ := hTbPb.exists_le
  obtain ⟨cc, dc, hlec⟩ := hTcrPb.exists_le
  have hTbPoly : PolynomiallyBounded (fun n => T_base n (pkLen n)) :=
    ((PolynomiallyBounded.const cb).mul
      (((PolynomiallyBounded.id.add hpk).add (.const 1)).pow db)).mono
      (Filter.Eventually.of_forall fun n => hleb (n, pkLen n))
  have hTcrPoly : PolynomiallyBounded (fun n => T_cr n n) :=
    ((PolynomiallyBounded.const cc).mul
      (((PolynomiallyBounded.id.add .id).add (.const 1)).pow dc)).mono
      (Filter.Eventually.of_forall fun n => hlec (n, n))
  refine negligible_of_le ((hnegSig _ Q hTbPoly hQpb).add (hnegCR _ hTcrPoly)) fun n =>
    hconc n (Q n) fun aux haux => (hQ₀ n aux).1.mono ?_
  exact Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq)

/-- **`Game.IndistinguishableWithin` presentation of asymptotic Theorem 13.4 recovery**. -/
theorem wordEUFCMA_hashAndSign_of_indistinguishableWithin
    {S : SignatureScheme} {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {pkLen : ℕ → ℕ} (hpk : PolynomiallyBounded pkLen)
    {ε_Sig : ℕ → ℕ × ℕ → ℝ≥0} {ε_CR : ℕ → ℕ → ℝ≥0}
    (hSig : Game.IndistinguishableWithin (fun a n => ProbComp.eval (S.eufCmaGame a n))
      (fun _ _ => PMF.pure false) (WithinForgerTimeAndQueriesUpTo pkLen) ε_Sig)
    (hnegSig : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => ε_Sig n (T n, Q n))
    (hCR : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (collisionGame H (fun _ _ => true) a n))
      (fun _ _ => PMF.pure false) (Game.WithinTimeUpTo (encProd encBits encBits) id) ε_CR)
    (hnegCR : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => ε_CR n (T n)) :
    (scheme S H hH hlen).EUFCMA :=
  wordEUFCMA_hashAndSign_of_concrete hH hlen hpk
    ((Game.indistinguishableWithin_pure_false_iff _ _ _).mp hSig) hnegSig
    ((Game.indistinguishableWithin_pure_false_iff _ _ _).mp hCR) hnegCR

end Cslib.Crypto.HashAndSign
