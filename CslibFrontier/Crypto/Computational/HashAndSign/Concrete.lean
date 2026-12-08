/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.HashAndSign
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Concrete key-fit and query-preservation bounds for hash-and-sign

Complements `CslibFrontier.Crypto.Computational.HashAndSign` ([KatzLindell2020], Construction 13.3
and Theorem 13.4, `#4088`) with:

1. **Game-support key-length fit**: `hashKeyLen pkLen n = 2 * pkLen n + n + 1` upper-bounds every
   packed verification/signing key word produced by `HashAndSign.keyGen S n` when `pkLen n` bounds
   the base key lengths on `(ProbComp.eval (S.keyGen n)).support`
   (`length_key_le_hashKeyLen_of_mem_support`). For `collisionGame`, supported hash keys `s`
   satisfy `s.length = n` via `BitString.length_of_mem_support_uniformList`.
2. **Exact signing-query preservation**: `isQueryBounded_baseForger` shows that `baseForger`
   forwards each queried message hashed under `s` via `hashSigningHandler` and preserves the
   forger's query budget `q` identically (`q ↦ q`), while `fixedCollisionForger` uses at most `1`
   signing query (`isQueryBounded_fixedCollisionForger`).

## Scope and limitations

* **Uniform hash-key specialization**: `HashAndSign.scheme` specializes [KatzLindell2020],
  Section 13.3, to uniform `n`-bit hash keys and `n`-bit digests (`BitString.sampleList n`),
  whereas Construction 13.3 allows a general key generator `Gen` and digest length `ℓ(n)`.
* **Asymptotic EUF-CMA theorem**: query-only security wrappers (`q`-bounded unrestricted
  adversaries can collide with probability `1` or forge with `0` queries) and pointwise
  `Game.WithinTimeUpTo` collision-resistance premises (without encoded description-size accounting,
  per-`n` finite control can memorize a colliding pair in linear I/O time; `#5285`) are omitted.
  For the computational uniform hash-key specialization, use the existing uniform strict-PPT
  theorem `SignatureScheme.EUFCMA.wordEUFCMA_hashAndSign`.

## Main definitions

* `Cslib.Crypto.HashAndSign.hashKeyLen`: bit-length bound `2 * pkLen n + n + 1` for packed keys
  `encProd encBits encBits (k₀, s)` with `k₀.length ≤ pkLen n` and `s.length = n`.

## Main results

* `Cslib.Crypto.HashAndSign.length_key_le_hashKeyLen_of_mem_support`: every packed `(pk, sk)` pair
  in the support of `HashAndSign.keyGen S n` has length at most `hashKeyLen pkLen n`.
* `Cslib.Crypto.HashAndSign.isQueryBounded_baseForger`,
  `Cslib.Crypto.HashAndSign.isQueryBounded_fixedCollisionForger`: exact query preservation for
  `baseForger` and `1`-query bound for `fixedCollisionForger`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 13.3 (Construction 13.3 and Theorem 13.4, pp. 467–468).
-/

public section

namespace Cslib.Crypto.HashAndSign

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

/-! ### Key-length budgets and game-support fit -/

/-- Bit-length upper bound `2 * pkLen n + n + 1` for a packed hash-and-sign public or secret key
`encProd encBits encBits (k₀, s)` whenever `k₀.length ≤ pkLen n` and `s.length = n`. -/
@[expose] def hashKeyLen (pkLen : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * pkLen n + n + 1

private theorem length_encProd_key_le_hashKeyLen {pkLen : ℕ → ℕ} {n : ℕ} {k₀ s : List Bool}
    (hk₀ : k₀.length ≤ pkLen n) (hsLen : s.length = n) :
    (encProd encBits encBits (k₀, s)).length ≤ hashKeyLen pkLen n := by
  rw [length_encProd, encBits_apply, encBits_apply, hsLen]
  dsimp only [hashKeyLen]
  omega

/-- Whenever `pkLen n` bounds both key components emitted by `S.keyGen n`, every packed key pair
`(pk, sk)` in `(ProbComp.eval (HashAndSign.keyGen S n)).support` fits inside `hashKeyLen pkLen n`.
-/
theorem length_key_le_hashKeyLen_of_mem_support (S : SignatureScheme)
    {pkLen : ℕ → ℕ} {n : ℕ}
    (hpk : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      keys.1.length ≤ pkLen n ∧ keys.2.length ≤ pkLen n)
    {pk sk : List Bool}
    (hmem : (pk, sk) ∈ (ProbComp.eval (keyGen S n)).support) :
    pk.length ≤ hashKeyLen pkLen n ∧ sk.length ≤ hashKeyLen pkLen n := by
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
  rcases hmem with ⟨keys, hkeys, s, hs, hpkEq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpkEq
  have hsLen : s.length = n := BitString.length_of_mem_support_uniformList hs
  exact ⟨length_encProd_key_le_hashKeyLen (hpk keys hkeys).1 hsLen,
    length_encProd_key_le_hashKeyLen (hpk keys hkeys).2 hsLen⟩

/-! ### Exact query preservation of `baseForger` and `fixedCollisionForger` -/

private theorem isQueryBounded_hashSigningHandler (H : List Bool → List Bool → List Bool)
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

end Cslib.Crypto.HashAndSign
