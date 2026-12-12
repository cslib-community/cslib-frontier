/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.DualRegev
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle

import CslibFrontier.Tactic.SuppCases

/-!
# Idealized GPV Salted Hash-and-Sign Signature Interface and Correctness

This module formalizes an idealized noncomputable `PMF` / `OracleComp` step toward the salted
lattice hash-and-sign signature scheme customarily attributed to [GentryPeikertVaikuntanathan2008]
as an instance of `Cslib.Crypto.Protocols.ROMSignature.Scheme`, and proves zero-error completeness
(`Cslib.Crypto.GPVSignature.gpvSigSchemeIdeal_correct`).
Notice that `gpvSigSchemeIdeal`'s `SignCoins` draws a clamped `2 ^ (w * n)` preimage table via
`PMF.pi` per signing call, so it is a distributional-only `PMF` construction (exponential in
`w * n`, not directly PPT-realizable); the tight EUF-CMA-to-SIS reduction lives separately in
`CslibFrontier.Crypto.Computational.GPVSignature.Security`, while strict-PPT realization,
word-level `ROMSignature.EUFCMA` under `SIS`, and source-checked `CslibFrontierResults/`
registration remain tracked under `#6861`, `#1213`, and `#640`.

## Salted ROM design

Signing a message `m` samples a fresh uniform salt `r ← Fin lam → Bool` and a preimage table
`table : (Fin n → ZMod (2 ^ w)) → GPVBoundedVec m bound` (drawn via `PMF.pi` from `T.samplePre`
clamped into `[-bound, bound]^m` via `gpvClampVec`), queries `H(m, r)` to obtain
`u ∈ (ZMod (2 ^ w))^n`, and returns `(r, (table u).val)` against `DualRegev.GPVTrapdoor` `T`.

## Main definitions

* `Cslib.Crypto.GPVSignature.GPVBoundedVec`, `Cslib.Crypto.GPVSignature.gpvClampVec`: bounded
  integer vectors in `[-bound, bound]^m` and coordinatewise clamping into `[-bound, bound]^m`.
* `Cslib.Crypto.GPVSignature.GPVSalt`, `Cslib.Crypto.GPVSignature.GPVSig`,
  `Cslib.Crypto.GPVSignature.gpvSyndromeOf`, `Cslib.Crypto.GPVSignature.gpvSigSchemeIdeal`:
  idealized salted GPV `ROMSignature.Scheme` (distributional `2 ^ (w * n)` preimage table in
  `SignCoins`).

## Main results

* `Cslib.Crypto.GPVSignature.gpvClampVec_val_eq_self`: clamping acts as the identity on already
  bounded integer vectors.
* `Cslib.Crypto.GPVSignature.gpvSigSchemeIdeal_correct`: zero-error completeness of
  `gpvSigSchemeIdeal` under `T.SamplesShortPreimages`.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for hard lattices and new
  cryptographic constructions*][GentryPeikertVaikuntanathan2008]
-/

public section

namespace Cslib.Crypto.GPVSignature

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.DualRegev
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### Bounded integer vectors and norm bridges -/

/-- An integer vector in `Fin m → ℤ` with every coordinate bounded in magnitude by `bound`. -/
@[ext]
structure GPVBoundedVec (m bound : ℕ) where
  /-- The underlying integer vector. -/
  val : Fin m → ℤ
  /-- Coordinatewise `ℓ_∞` bound `|(val i)| ≤ bound`. -/
  bounded : ∀ i, (val i).natAbs ≤ bound

instance {m bound : ℕ} : DecidableEq (GPVBoundedVec m bound) := fun a b =>
  decidable_of_iff (a.val = b.val)
    ⟨GPVBoundedVec.ext, congrArg GPVBoundedVec.val⟩

instance {m bound : ℕ} : Finite (GPVBoundedVec m bound) := by
  let box : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(bound : ℤ)) (bound : ℤ)
  refine Finite.of_injective
    (fun v : GPVBoundedVec m bound =>
      (⟨v.val, Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (abs_le.mp
        (Int.abs_eq_natAbs (v.val i) ▸ Int.ofNat_le.mpr (v.bounded i)))⟩ :
        {e // e ∈ box}))
    (fun _ _ h => GPVBoundedVec.ext (congrArg Subtype.val h))

/-- Clamp an integer vector coordinatewise into `GPVBoundedVec m bound` (every coordinate maps
into `[-bound, bound]`, acting as the identity on vectors already satisfying `|e i| ≤ bound`). -/
@[expose] def gpvClampVec {m : ℕ} (bound : ℕ) (e : Fin m → ℤ) : GPVBoundedVec m bound :=
  ⟨fun i => max (-(bound : ℤ)) (min (bound : ℤ) (e i)), fun _ => by omega⟩

/-- Clamping acts as the identity on vectors already bounded in `[-bound, bound]`. -/
theorem gpvClampVec_val_eq_self {m bound : ℕ} {e : Fin m → ℤ}
    (he : ∀ i, (e i).natAbs ≤ bound) :
    (gpvClampVec bound e).val = e :=
  funext fun i => by
    have hi := he i
    dsimp only [gpvClampVec]
    omega

/-! ### Salted GPV hash-and-sign signature scheme -/

/-- A `lam`-bit salt for randomized GPV signing. -/
abbrev GPVSalt (lam : ℕ) := Fin lam → Bool

/-- A salted GPV signature `(r, e)` consisting of salt `r` and short preimage `e ∈ ℤ^m`. -/
abbrev GPVSig (m lam : ℕ) := GPVSalt lam × (Fin m → ℤ)

/-- Syndrome map `e ↦ eᵀ A` modulo `2 ^ w` matching `DualRegev`. -/
@[expose] def gpvSyndromeOf {n m w : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (e : Fin m → ℤ) : Fin n → ZMod (2 ^ w) :=
  castVector w e ᵥ* A

/-- Idealized distributional salted GPV hash-and-sign signature scheme using `DualRegev.GPVTrapdoor`
`T`. Notice `SignCoins` pre-samples a table of `gpvClampVec`-clamped preimages across all
`2 ^ (w * n)` syndromes via `PMF.pi` per signing call (distributional-only, exponential in
`w * n`, not directly PPT-realizable; PPT realization and clamping removal remain tracked in
`#6861`, `#1213`, and `#640`). -/
@[expose] noncomputable def gpvSigSchemeIdeal {n m w : ℕ} {Trapdoor : Type}
    (T : GPVTrapdoor n m w Trapdoor) (M : Type) (lam bound : ℕ) :
    ROMSignature.Scheme (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) Trapdoor M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)) where
  keyGen := ProbComp.eval T.trapGen
  SignCoins := GPVSalt lam × ((Fin n → ZMod (2 ^ w)) → GPVBoundedVec m bound)
  signCoins tr _ :=
    (PMF.uniformOfFintype (GPVSalt lam)).bind fun r =>
      (PMF.pi fun u => (ProbComp.eval (T.samplePre tr u)).map (gpvClampVec bound)).map (r, ·)
  sign _ msg coins := do
    let u ← OracleComp.query (msg, coins.1)
    return (coins.1, (coins.2 u).val)
  verify A msg sig := do
    let u ← OracleComp.query (msg, sig.1)
    return decide (gpvSyndromeOf A sig.2 = u ∧ ∀ i, (sig.2 i).natAbs ≤ bound)

/-- Zero-error completeness of `gpvSigSchemeIdeal`: whenever `T.SamplesShortPreimages bound`,
every honest signature verifies with probability `1` against any initial random-oracle cache. -/
theorem gpvSigSchemeIdeal_correct {n m w lam bound : ℕ} {Trapdoor M : Type} [DecidableEq M]
    (T : GPVTrapdoor n m w Trapdoor) (hT : T.SamplesShortPreimages bound) :
    (gpvSigSchemeIdeal T M lam bound).Correct := by
  intro keys hkeys msg coins hcoins cache signed hsigned verified hverified
  rcases coins with ⟨r, table⟩
  supp_cases hcoins [gpvSigSchemeIdeal] with ⟨r', table', htable, heq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  simp only [gpvSigSchemeIdeal, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hsigned
  supp_cases hsigned with ⟨⟨u, cache'⟩, horacle, rfl⟩
  have hlookup : cache'.lookup (msg, r') = some u := by
    cases hloc : cache.lookup (msg, r') <;>
      supp_cases horacle [ROMSignature.oracle, memoize, hloc]
    · simp
    · exact hloc
  have htab_u := (PMF.mem_support_pi_iff _ table').mp htable u
  supp_cases htab_u with ⟨e, he_supp, he_eq⟩
  obtain ⟨hsyn, hshort⟩ := hT keys hkeys u e he_supp
  have hval : (table' u).val = e := by
    rw [← he_eq]
    exact gpvClampVec_val_eq_self hshort
  simp only [gpvSigSchemeIdeal, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hverified
  change verified ∈ (((ROMSignature.oracle (Fin n → ZMod (2 ^ w)) (msg, r')).run cache').bind
    fun x => PMF.pure (decide (gpvSyndromeOf keys.1 (table' u).val = x.1 ∧
      ∀ i, ((table' u).val i).natAbs ≤ bound), x.2)).support at hverified
  rw [ROMSignature.run_oracle_of_lookup_eq_some hlookup, PMF.pure_bind,
    PMF.mem_support_pure_iff] at hverified
  rw [hverified]
  simp only [hval, gpvSyndromeOf, hsyn, hshort, and_self, decide_true, implies_true]

end Cslib.Crypto.GPVSignature
