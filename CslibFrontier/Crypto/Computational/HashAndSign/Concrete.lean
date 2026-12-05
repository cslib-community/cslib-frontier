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
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete key-fit and query-preservation bounds for hash-and-sign

Complements `CslibFrontier.Crypto.Computational.HashAndSign` ([KatzLindell2020], Construction 13.3
and Theorem 13.4) with:

1. **Game-support key-length fit**: `hashKeyLen pkLen n = 2 * pkLen n + n + 1` upper-bounds every
   packed verification/signing key word produced by `(HashAndSign.scheme S H hH hlen).keyGen n`
   when `pkLen` bounds the base key lengths on `(ProbComp.eval (S.keyGen n)).support`, and
   `exists_poly_pkLen` extracts such a unary polynomial-time computable `pkLen` from `S.keyGen_ppt`.
   For `collisionGame`, supported hash keys `s` satisfy `s.length = n`.
2. **Exact signing-query preservation**: `isQueryBounded_baseForger` shows that `baseForger`
   forwards each queried message hashed under `s` via `hashSigningHandler` and preserves the
   forger's query budget `q` identically (`q ↦ q`), while `fixedCollisionForger` uses at most `1`
   signing query (`isQueryBounded_fixedCollisionForger`).

## Scope and limitations

* **Uniform hash-key specialization**: `HashAndSign.scheme` specializes [KatzLindell2020],
  Section 13.3, to uniform `n`-bit hash keys and `n`-bit digests (`BitString.sampleList n`),
  whereas Construction 13.3 allows a general key generator `Gen` and digest length `ℓ(n)`.
* **Asymptotic EUF-CMA theorem**: we intentionally omit query-only security wrappers (`q`-bounded
  unrestricted adversaries can compress to collide with probability `1` or output valid forged
  signatures with `0` queries) and pointwise `Game.WithinTimeUpTo` collision-resistance premises
  (without installed-code size accounting, per-`n` finite control can store a collision table in
  `6 * n + 8` steps). Until the concrete resource model accounts for installed code, use the
  existing uniform strict PPT theorem `SignatureScheme.EUFCMA.wordEUFCMA_hashAndSign` for the
  computational uniform hash-key specialization.

## Main definitions

* `Cslib.Crypto.HashAndSign.hashKeyLen`: bit-length bound `2 * pkLen n + n + 1` for packed keys
  `encProd encBits encBits (pk₀, s)` with `pk₀.length ≤ pkLen n` and `s.length = n`.

## Main results

* `Cslib.Crypto.HashAndSign.polynomiallyBounded_hashKeyLen`: `hashKeyLen` preserves polynomial
  boundedness.
* `Cslib.Crypto.HashAndSign.length_key_le_hashKeyLen_of_mem_support`,
  `Cslib.Crypto.HashAndSign.exists_poly_pkLen`: proofs that the packed `(pk, sk)` keys of
  `scheme.keyGen` fit their declared budgets (while `collisionGame` hash keys `s` satisfy
  `s.length = n` via `BitString.length_of_mem_support_uniformList`).
* `Cslib.Crypto.HashAndSign.isQueryBounded_hashSigningHandler`,
  `Cslib.Crypto.HashAndSign.isQueryBounded_baseForger`,
  `Cslib.Crypto.HashAndSign.isQueryBounded_fixedCollisionForger`: exact query preservation for
  `baseForger` and `1`-query bound for `fixedCollisionForger`.
* `Cslib.Crypto.HashAndSign.succProbability_eufCmaGame_le_on_keySupport`: finite pointwise
  split paired with exact query preservation on the supported key domain.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 13.3 (Construction 13.3 and Theorem 13.4, pp. 467–468).
-/

public section

namespace Cslib.Crypto.HashAndSign

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

/-! ### Key-length budgets and game-support fit -/

/-- Bit-length upper bound `2 * pkLen n + n + 1` for a packed hash-and-sign public or secret key
`encProd encBits encBits (k₀, s)` whenever `k₀.length ≤ pkLen n` and `s.length = n`. -/
@[expose] def hashKeyLen (pkLen : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * pkLen n + n + 1

/-- `hashKeyLen` preserves polynomial boundedness. -/
theorem polynomiallyBounded_hashKeyLen {pkLen : ℕ → ℕ} (hpk : PolynomiallyBounded pkLen) :
    PolynomiallyBounded (hashKeyLen pkLen) :=
  (((PolynomiallyBounded.const 2).mul hpk).add .id).add (.const 1)

/-- Any encoded pair `encProd encBits encBits (k₀, s)` with `k₀.length ≤ pkLen n` and
`s.length = n` has bit-length at most `hashKeyLen pkLen n`. -/
theorem length_encProd_key_le_hashKeyLen {pkLen : ℕ → ℕ} {n : ℕ} {k₀ s : List Bool}
    (hk₀ : k₀.length ≤ pkLen n) (hsLen : s.length = n) :
    (encProd encBits encBits (k₀, s)).length ≤ hashKeyLen pkLen n := by
  rw [length_encProd, encBits_apply, encBits_apply, hsLen]
  dsimp only [hashKeyLen]
  omega

/-- Whenever `pkLen n` bounds both key components emitted by `S.keyGen n`, every key pair `(pk, sk)`
in `(ProbComp.eval ((scheme S H hH hlen).keyGen n)).support` fits inside `hashKeyLen pkLen n`. -/
theorem length_key_le_hashKeyLen_of_mem_support (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {pkLen : ℕ → ℕ} {n : ℕ}
    (hpk : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      keys.1.length ≤ pkLen n ∧ keys.2.length ≤ pkLen n)
    {pk sk : List Bool}
    (hmem : (pk, sk) ∈ (ProbComp.eval ((scheme S H hH hlen).keyGen n)).support) :
    pk.length ≤ hashKeyLen pkLen n ∧ sk.length ≤ hashKeyLen pkLen n := by
  simp only [scheme, keyGen, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
  rcases hmem with ⟨keys, hkeys, s, hs, hpkEq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpkEq
  have hsLen : s.length = n := BitString.length_of_mem_support_uniformList hs
  exact ⟨length_encProd_key_le_hashKeyLen (hpk keys hkeys).1 hsLen,
    length_encProd_key_le_hashKeyLen (hpk keys hkeys).2 hsLen⟩

/-- Extract a unary polynomial-time computable, polynomially bounded key-length cap `pkLen` covering
both keys of `S.keyGen n` (and hence covering `scheme.keyGen n` via `hashKeyLen pkLen n`). -/
theorem exists_poly_pkLen (S : SignatureScheme) :
    ∃ pkLen : ℕ → ℕ,
      ComputableInPolyTime pkLen encUnary encUnary ∧
      PolynomiallyBounded pkLen ∧
      ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
        keys.1.length ≤ pkLen n ∧ keys.2.length ≤ pkLen n := by
  obtain ⟨ck, dk, hlenk⟩ := S.keyGen_ppt.length_le
  refine ⟨fun n => ck * ((encUnary n).length + 1) ^ dk, by fun_prop, ?_,
    fun n keys hkeys => ?_⟩
  · refine (PolynomiallyBounded.const ck).mul ?_
    simpa [encUnary_apply] using (PolynomiallyBounded.id.add (.const 1)).pow dk
  · have hk := hlenk n keys hkeys
    have h1 : keys.1.length ≤ (encProd encBits encBits keys).length := by
      rw [length_encProd, encBits_apply, encBits_apply]
      omega
    have h2 : keys.2.length ≤ (encProd encBits encBits keys).length := by
      rw [length_encProd, encBits_apply, encBits_apply]
      omega
    exact ⟨h1.trans hk, h2.trans hk⟩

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

/-- **Exact factor-`1` query preservation of `baseForger`**: if `adversary n ⟨pk₀, s⟩` issues at
most `q` signing queries for every `n`-bit hash key `s`, then `baseForger H bound adversary n pk₀`
issues at most `q` signing queries to the base signature scheme. -/
theorem isQueryBounded_baseForger (H : List Bool → List Bool → List Bool)
    (bound : ℕ → ℕ) (adversary : Forger) {n q : ℕ} {pk₀ : List Bool}
    (hQ : ∀ s : List Bool, s.length = n →
      (adversary n (encProd encBits encBits (pk₀, s))).IsQueryBounded q) :
    (baseForger H bound adversary n pk₀).IsQueryBounded q := by
  unfold baseForger
  simpa only [Nat.zero_add] using
    OracleComp.IsCostBounded.bind_on_support
      (ProbOracleComp.IsQueryBounded.sample (BitString.sampleList n)) fun s hsMem => by
      rw [ProbOracleComp.support_sample, BitString.eval_sampleList] at hsMem
      exact (ProbOracleComp.IsCostBounded.run_interpret
        (fun req st => isQueryBounded_hashSigningHandler H s (bound n) req st)
        (hQ s (BitString.length_of_mem_support_uniformList hsMem)) ()).bind fun out =>
          OracleComp.IsCostBounded.pure (H s out.1.1, out.1.2) 0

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

/-! ### Finite split on supported keys and uniform computational specialization -/

/-- For any `pkLen`-bounded base key generator and any forger whose query count on packed public
keys up to `hashKeyLen pkLen n` is bounded by `q`, both the pointwise two-term advantage split of
`HashAndSign.succProbability_eufCmaGame_le` and exact `q`-query preservation for `baseForger` on
every supported `S.keyGen n` public key hold simultaneously. -/
theorem succProbability_eufCmaGame_le_on_keySupport (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {bound pkLen : ℕ → ℕ}
    (hbound : ∀ n : ℕ, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg : List Bool, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    (hpk : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      keys.1.length ≤ pkLen n ∧ keys.2.length ≤ pkLen n)
    (adversary : Forger) (q : ℕ → ℕ)
    (hQ : ∀ n, ∀ pk, pk.length ≤ hashKeyLen pkLen n → (adversary n pk).IsQueryBounded (q n))
    (n : ℕ) :
    Game.succProbability (ProbComp.eval ((scheme S H hH hlen).eufCmaGame adversary n)) ≤
        Game.succProbability (ProbComp.eval (S.eufCmaGame (baseForger H bound adversary) n)) +
          Game.succProbability
            (ProbComp.eval (collisionGame H (fun _ _ => true)
              (collisionFinder S H hH hlen adversary) n)) ∧
      ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
        (baseForger H bound adversary n keys.1).IsQueryBounded (q n) :=
  ⟨succProbability_eufCmaGame_le S H hH hlen hbound adversary n, fun keys hkeys =>
    isQueryBounded_baseForger H bound adversary fun _ hsLen =>
      hQ n _ (length_encProd_key_le_hashKeyLen (hpk n keys hkeys).1 hsLen)⟩

end Cslib.Crypto.HashAndSign
