/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Experiment
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import CslibFrontier.Probability.PMF.Bind

/-!
# Boneh–Gentry–Waters Broadcast Encryption: Fixed-Group Algebraic and Exact-PMF Core

This module formalizes the **fixed-group algebraic and exact-`PMF` core** of the asymmetric-pairing
generalization of the Boneh–Gentry–Waters broadcast encryption construction (Boneh, Gentry, and
Waters, CRYPTO 2005) over additive `ZMod q`-modules `G₁`, `G₂`, `GT` equipped with a
`ZMod q`-bilinear pairing `pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT` and generators `g₁ : G₁`,
`g₂ : G₂`.

Note on secret parameters vs. public-key tables: `encHeader`, `sessionKey`, and `decKey` take the
secret trapdoors `(α, γ)` directly rather than reading from a system public-key table. Only
`decKeyWith` accepts a syntactic punctured table `pk₁ : (k : ℕ) → k ≠ n + 1 → G₁` (proved equal
to `decKey` whenever `pk₁` agrees with `pkPow g₁ α` on `[1, 2 * n] \ {n + 1}`).

## Scope

This module formalizes only the fixed-group algebraic identities and finite-`PMF` distributions:
1. **Punctured-table decapsulation equivalence and algebraic identities** (`Header`, `pkPow`,
   `userKey`, `encHeader`, `sessionKey`, `decKeyWith`, `decKey`): `decKeyWith_eq_decKey_of_agree`
   bridges syntactic punctured-table decapsulation (`k ≠ n + 1` enforced by argument type) to
   `decKey`; `decKey_encHeader_general`, `decKey_encHeader`, `decKey_encHeader_of_notMem`, and
   `decKey_encHeader_of_notMem_ne_sessionKey` prove recipient completeness, excluded-user collapse
   to `0`, wrong-key shift `pair (userKey ... i - d') (t • g₂)`, and nonzero separation for
   prime `q`.
2. **Exact `PMF` uniformity** (`sampleSessionKey`, `sampleEncHeader`): for uniform `t : ZMod q`
   (`NeZero q`), `eval_decKey_sampleEncHeader` maps authorized recipients to `sampleSessionKey` and
   non-recipients to `PMF.pure 0`; for prime `q`, `eval_sampleSessionKey_uniform` and
   `eval_sampleHeaderC0_uniform` establish exact uniformity on `GT` and `G₂`.

Out of scope: the computational `n`-BDHE hardness assumption, collusion-resistant semantic
security, `PairingGroupFamily` / PPT word encodings, and symmetric-group setup (BGW's original
construction uses a symmetric pairing `G₁ = G₂`). No section or page numbers of Boneh, Gentry, and
Waters (CRYPTO 2005) are cited here.

## Main definitions

* `Cslib.Crypto.BGWBroadcastEnc.Header`: two-component broadcast encapsulation header `(c₀, c₁)`.
* `Cslib.Crypto.BGWBroadcastEnc.pkPow`, `Cslib.Crypto.BGWBroadcastEnc.userKey`: group powers
  `α ^ j • g` and per-user secret keys `(γ * α ^ (i.val + 1)) • g₁`.
* `Cslib.Crypto.BGWBroadcastEnc.encHeader`, `Cslib.Crypto.BGWBroadcastEnc.sessionKey`,
  `Cslib.Crypto.BGWBroadcastEnc.decKeyWith`, `Cslib.Crypto.BGWBroadcastEnc.decKey`: algebraic
  encapsulation, session key, punctured-table decapsulation, and trapdoor decapsulation.
* `Cslib.Crypto.BGWBroadcastEnc.sampleSessionKey`,
  `Cslib.Crypto.BGWBroadcastEnc.sampleEncHeader`: probabilistic KEM samplers over uniform
  `t : ZMod q`.

## Main results

Fixed-group algebraic and exact-`PMF` results:

* `Cslib.Crypto.BGWBroadcastEnc.decKeyWith_eq_decKey_of_agree`: equivalence between punctured-table
  decapsulation `decKeyWith` and `decKey` when agreeing with `pkPow g₁ α` on
  `[1, 2 * n] \ {n + 1}`.
* `Cslib.Crypto.BGWBroadcastEnc.decKey_encHeader_general`,
  `Cslib.Crypto.BGWBroadcastEnc.decKey_encHeader`,
  `Cslib.Crypto.BGWBroadcastEnc.decKey_encHeader_of_notMem`,
  `Cslib.Crypto.BGWBroadcastEnc.decKey_encHeader_of_notMem_ne_sessionKey`: master decapsulation
  identity, authorized recipient completeness, excluded-user collapse to `0`, and separation from
  `sessionKey`.
* `Cslib.Crypto.BGWBroadcastEnc.eval_sampleSessionKey_uniform`,
  `Cslib.Crypto.BGWBroadcastEnc.eval_sampleHeaderC0_uniform`,
  `Cslib.Crypto.BGWBroadcastEnc.eval_decKey_sampleEncHeader`: exact `PMF` uniformity of the
  session key and header `c₀` component, and exact decapsulation distribution.
-/

public section

namespace Cslib.Crypto.BGWBroadcastEnc

open Cslib.Probability
open scoped ENNReal

/-- Broadcast encapsulation header `(c₀, c₁)` in `G₂ × G₂`. -/
@[ext]
structure Header (G₂ : Type*) where
  /-- Encapsulation randomness commitment `t • g₂`. -/
  c₀ : G₂
  /-- Recipient-set-masked key encapsulation element. -/
  c₁ : G₂
  deriving DecidableEq

section Algebraic

variable {q : ℕ} {G₁ G₂ GT : Type*}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Public-key power `α ^ j • g` in a `ZMod q`-module `G`. -/
@[expose] def pkPow {G : Type*} [SMul (ZMod q) G] (g : G) (α : ZMod q) (j : ℕ) : G :=
  α ^ j • g

/-- Private user decryption key `d_i = (γ * α ^ (i.val + 1)) • g₁`. -/
@[expose] def userKey (g₁ : G₁) {n : ℕ} (α γ : ZMod q) (i : Fin n) : G₁ :=
  (γ * α ^ (i.val + 1)) • g₁

/-- Broadcast encryption header `⟨t • g₂, t • (γ • g₂ + ∑ j ∈ S, α ^ (n - j.val) • g₂)⟩`. -/
@[expose] def encHeader (g₂ : G₂) {n : ℕ} (α γ : ZMod q) (S : Finset (Fin n))
    (t : ZMod q) : Header G₂ :=
  ⟨t • g₂, t • (γ • g₂ + ∑ j ∈ S, pkPow g₂ α (n - j.val))⟩

/-- Shared session key `(t * α ^ (n + 1)) • pair g₁ g₂`. -/
@[expose] def sessionKey (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂)
    (n : ℕ) (α t : ZMod q) : GT :=
  (t * α ^ (n + 1)) • pair g₁ g₂

/-- Decapsulation from an explicit punctured public-key table `pk₁ : (k : ℕ) → k ≠ n + 1 → G₁`,
syntactically preventing any query at exponent `n + 1`. -/
@[expose] def decKeyWith (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) {n : ℕ}
    (pk₁ : (k : ℕ) → k ≠ n + 1 → G₁) (d_i : G₁) (S : Finset (Fin n)) (i : Fin n)
    (hdr : Header G₂) : GT :=
  pair (pk₁ (i.val + 1) (by omega)) hdr.c₁ -
    pair (d_i + ∑ j ∈ S.erase i,
      if hj : j = i then 0
      else pk₁ (n + 1 + i.val - j.val) (by have := Fin.val_ne_of_ne hj; omega)) hdr.c₀

/-- Broadcast decapsulation using `pkPow g₁ α`. -/
@[expose] def decKey (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) {n : ℕ} (α : ZMod q)
    (d_i : G₁) (S : Finset (Fin n)) (i : Fin n) (hdr : Header G₂) : GT :=
  pair (pkPow g₁ α (i.val + 1)) hdr.c₁ -
    pair (d_i + ∑ j ∈ S.erase i, pkPow g₁ α (n + 1 + i.val - j.val)) hdr.c₀

/-- Any punctured key table `pk₁` agreeing with `pkPow g₁ α` on `[1, 2 * n] \ {n + 1}` produces the
same `decKeyWith` output as `decKey`. -/
theorem decKeyWith_eq_decKey_of_agree (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) {n : ℕ}
    (α : ZMod q) (pk₁ : (k : ℕ) → k ≠ n + 1 → G₁)
    (hagree : ∀ k (hk : k ≠ n + 1), 1 ≤ k → k ≤ 2 * n → pk₁ k hk = pkPow g₁ α k)
    (d_i : G₁) (S : Finset (Fin n)) (i : Fin n) (hdr : Header G₂) :
    decKeyWith pair pk₁ d_i S i hdr = decKey pair g₁ α d_i S i hdr := by
  have hfst : pk₁ (i.val + 1) (by omega) = pkPow g₁ α (i.val + 1) :=
    hagree (i.val + 1) (by omega) (by omega) (by omega)
  have hsnd : ∑ j ∈ S.erase i,
      (if hj : j = i then 0
        else pk₁ (n + 1 + i.val - j.val) (by have := Fin.val_ne_of_ne hj; omega)) =
      ∑ j ∈ S.erase i, pkPow g₁ α (n + 1 + i.val - j.val) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [hne, ↓reduceDIte]
    have hval : j.val ≠ i.val := Fin.val_ne_of_ne hne
    exact hagree (n + 1 + i.val - j.val) (by omega) (by omega) (by omega)
  simp only [decKeyWith, decKey, hfst, hsnd]

private theorem pair_pkPow_encHeader (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁)
    (g₂ : G₂) {n : ℕ} (α γ : ZMod q) (S : Finset (Fin n)) (i : Fin n) (t : ZMod q) :
    pair (pkPow g₁ α (i.val + 1)) (encHeader g₂ α γ S t).c₁ =
      (t * γ * α ^ (i.val + 1)) • pair g₁ g₂ +
        ∑ j ∈ S, (t * α ^ (n + 1 + i.val - j.val)) • pair g₁ g₂ := by
  simp only [encHeader, pkPow, map_smul, LinearMap.smul_apply, map_add,
    map_sum, smul_add, Finset.smul_sum, smul_smul]
  refine congrArg₂ (· + ·) (by congr 1) (Finset.sum_congr rfl fun j _ => ?_)
  congr 1
  calc t * α ^ (n - j.val) * α ^ (i.val + 1)
      = t * (α ^ (i.val + 1) * α ^ (n - j.val)) := by ring
    _ = t * α ^ (i.val + 1 + (n - j.val)) := by rw [← pow_add]
    _ = t * α ^ (n + 1 + i.val - j.val) := by
        rw [show (i.val + 1) + (n - j.val) = n + 1 + i.val - j.val by omega]

private theorem pair_decMask_c0 (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂)
    {n : ℕ} (α γ : ZMod q) (S : Finset (Fin n)) (i : Fin n) (t : ZMod q) (d' : G₁) :
    pair (d' + ∑ j ∈ S.erase i, pkPow g₁ α (n + 1 + i.val - j.val)) (t • g₂) =
      (t * γ * α ^ (i.val + 1)) • pair g₁ g₂ - pair (userKey g₁ α γ i - d') (t • g₂) +
        ∑ j ∈ S.erase i, (t * α ^ (n + 1 + i.val - j.val)) • pair g₁ g₂ := by
  have hd : pair d' (t • g₂) =
      (t * γ * α ^ (i.val + 1)) • pair g₁ g₂ - pair (userKey g₁ α γ i - d') (t • g₂) := by
    have hsplit : d' = userKey g₁ α γ i - (userKey g₁ α γ i - d') := (sub_sub_cancel _ _).symm
    have huk : pair (userKey g₁ α γ i) (t • g₂) = (t * γ * α ^ (i.val + 1)) • pair g₁ g₂ := by
      simp only [userKey, map_smul, LinearMap.smul_apply, smul_smul]
      congr 1
      ring
    conv_lhs => rw [hsplit]
    rw [map_sub, LinearMap.sub_apply, huk]
  rw [map_add, LinearMap.add_apply, hd, map_sum, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pkPow, map_smul, LinearMap.smul_apply, smul_smul]

/-- Master decapsulation identity for arbitrary key `d'` and recipient set `S`:
if `i ∈ S`, decapsulation yields `sessionKey + pair (userKey ... i - d') (t • g₂)`;
if `i ∉ S`, decapsulation yields `pair (userKey ... i - d') (t • g₂)`. -/
theorem decKey_encHeader_general (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂)
    {n : ℕ} (α γ : ZMod q) (d' : G₁) (S : Finset (Fin n)) (i : Fin n) (t : ZMod q) :
    decKey pair g₁ α d' S i (encHeader g₂ α γ S t) =
      (if i ∈ S then sessionKey pair g₁ g₂ n α t else 0) +
        pair (userKey g₁ α γ i - d') (t • g₂) := by
  classical
  have h1 := pair_pkPow_encHeader pair g₁ g₂ α γ S i t
  have h2 := pair_decMask_c0 pair g₁ g₂ α γ S i t d'
  rw [decKey, h1]
  have hc0 : (encHeader g₂ α γ S t).c₀ = t • g₂ := rfl
  rw [hc0, h2]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, sessionKey]
    rw [← Finset.add_sum_erase S (fun j => (t * α ^ (n + 1 + i.val - j.val)) • pair g₁ g₂) hi]
    have hdiag : n + 1 + i.val - i.val = n + 1 := by omega
    rw [hdiag]
    abel
  · simp only [hi, ↓reduceIte, zero_add, Finset.erase_eq_of_notMem hi]
    abel

/-- **Completeness**: for every authorized recipient `i ∈ S`, decapsulating `encHeader` with
`userKey g₁ α γ i` recovers `sessionKey` identically. -/
theorem decKey_encHeader (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂)
    {n : ℕ} (α γ : ZMod q) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (t : ZMod q) :
    decKey pair g₁ α (userKey g₁ α γ i) S i (encHeader g₂ α γ S t) =
      sessionKey pair g₁ g₂ n α t := by
  rw [decKey_encHeader_general]
  simp only [hi, ↓reduceIte, sub_self, map_zero, LinearMap.zero_apply, add_zero]

/-- **Non-recipient collapse**: for any excluded user `i ∉ S`, decapsulating `encHeader` with
`userKey g₁ α γ i` produces `0`. -/
theorem decKey_encHeader_of_notMem (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂)
    {n : ℕ} (α γ : ZMod q) {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (t : ZMod q) :
    decKey pair g₁ α (userKey g₁ α γ i) S i (encHeader g₂ α γ S t) = 0 := by
  rw [decKey_encHeader_general]
  simp only [hi, ↓reduceIte, sub_self, map_zero, LinearMap.zero_apply, add_zero]

/-- **Non-recipient separation**: when `q` is prime, `t ≠ 0`, `α ≠ 0`, and `pair g₁ g₂ ≠ 0`,
an excluded user `i ∉ S` receives `0 ≠ sessionKey`. -/
theorem decKey_encHeader_of_notMem_ne_sessionKey [Fact q.Prime]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) {n : ℕ}
    {α γ t : ZMod q} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (ht : t ≠ 0) (hα : α ≠ 0) (hpair : pair g₁ g₂ ≠ 0) :
    decKey pair g₁ α (userKey g₁ α γ i) S i (encHeader g₂ α γ S t) ≠
      sessionKey pair g₁ g₂ n α t := by
  rw [decKey_encHeader_of_notMem pair g₁ g₂ α γ hi t]
  exact Ne.symm (smul_ne_zero (mul_ne_zero ht (pow_ne_zero (n + 1) hα)) hpair)

end Algebraic

section Probability

variable {q : ℕ} {G₁ G₂ GT : Type}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Probabilistic session-key sampler drawing `t ← ProbComp.uniform (ZMod q)`. -/
@[expose] noncomputable def sampleSessionKey [NeZero q]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (n : ℕ) (α : ZMod q) :
    ProbComp GT := do
  let t ← ProbComp.uniform (ZMod q)
  return sessionKey pair g₁ g₂ n α t

/-- Probabilistic header encapsulation drawing `t ← ProbComp.uniform (ZMod q)`. -/
@[expose] noncomputable def sampleEncHeader [NeZero q] (g₂ : G₂) {n : ℕ} (α γ : ZMod q)
    (S : Finset (Fin n)) : ProbComp (Header G₂) := do
  let t ← ProbComp.uniform (ZMod q)
  return encHeader g₂ α γ S t

private theorem smul_bijective_of_card_eq [Fact q.Prime] {M : Type} [AddCommGroup M]
    [Module (ZMod q) M] [Fintype M] (hcard : Fintype.card M = q) {m : M} (hm : m ≠ 0)
    {c : ZMod q} (hc : c ≠ 0) :
    Function.Bijective (fun t : ZMod q => (t * c) • m) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [hcard]⟩
  intro t₁ t₂ heq
  exact mul_right_cancel₀ hc (smul_left_injective (ZMod q) hm heq)

/-- **Session-key uniformity**: when `q` is prime, `α ≠ 0`, `pair g₁ g₂ ≠ 0`, and
`Fintype.card GT = q`, drawing `t` uniformly yields the exact uniform distribution on `GT`. -/
theorem eval_sampleSessionKey_uniform [Fact q.Prime] [Fintype GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (n : ℕ) {α : ZMod q}
    (hα : α ≠ 0) (hpair : pair g₁ g₂ ≠ 0) (hcard : Fintype.card GT = q) :
    ProbComp.eval (sampleSessionKey pair g₁ g₂ n α) = PMF.uniformOfFintype GT := by
  have : Nonempty GT :=
    Fintype.card_pos_iff.mp (hcard ▸ Nat.Prime.pos Fact.out)
  have hbij := smul_bijective_of_card_eq hcard hpair (pow_ne_zero (n + 1) hα)
  simp only [sampleSessionKey, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  change PMF.map (fun t => sessionKey pair g₁ g₂ n α t) (PMF.uniformOfFintype (ZMod q)) =
    PMF.uniformOfFintype GT
  exact PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hbij)

/-- **Header `c₀` uniformity**: when `q` is prime, `g₂ ≠ 0`, and `Fintype.card G₂ = q`, the
first component `hdr.c₀` of `sampleEncHeader` is distributed uniformly over `G₂`. -/
theorem eval_sampleHeaderC0_uniform [Fact q.Prime] [Fintype G₂]
    (g₂ : G₂) {n : ℕ} (α γ : ZMod q) (S : Finset (Fin n)) (hg₂ : g₂ ≠ 0)
    (hcard : Fintype.card G₂ = q) :
    ProbComp.eval (do
        let hdr ← sampleEncHeader g₂ α γ S
        return hdr.c₀) = PMF.uniformOfFintype G₂ := by
  have : Nonempty G₂ :=
    Fintype.card_pos_iff.mp (hcard ▸ Nat.Prime.pos Fact.out)
  have hbij : Function.Bijective (fun t : ZMod q => t • g₂) := by
    simpa only [mul_one] using smul_bijective_of_card_eq hcard hg₂ one_ne_zero
  simp only [sampleEncHeader, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    encHeader, PMF.bind_bind, PMF.pure_bind]
  change PMF.map (fun t : ZMod q => t • g₂) (PMF.uniformOfFintype (ZMod q)) =
    PMF.uniformOfFintype G₂
  exact PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hbij)

/-- **Decapsulation distribution**: decapsulating a sampled `encHeader` with `userKey g₁ α γ i`
yields `ProbComp.eval (sampleSessionKey ...)` (`= PMF.uniformOfFintype GT` under non-degeneracy)
when `i ∈ S`, and the point mass `PMF.pure 0` when `i ∉ S`. -/
theorem eval_decKey_sampleEncHeader [NeZero q] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) {n : ℕ} (α γ : ZMod q) (S : Finset (Fin n)) (i : Fin n) :
    ProbComp.eval (do
        let hdr ← sampleEncHeader g₂ α γ S
        return decKey pair g₁ α (userKey g₁ α γ i) S i hdr) =
      if i ∈ S then ProbComp.eval (sampleSessionKey pair g₁ g₂ n α) else PMF.pure 0 := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, sampleEncHeader, sampleSessionKey, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    congr 1
    ext t
    rw [decKey_encHeader pair g₁ g₂ α γ hi t]
  · simp only [hi, ↓reduceIte, sampleEncHeader, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    have hconst : (fun t : ZMod q =>
        PMF.pure (decKey pair g₁ α (userKey g₁ α γ i) S i (encHeader g₂ α γ S t))) =
        fun _ => PMF.pure 0 := by
      ext t
      rw [decKey_encHeader_of_notMem pair g₁ g₂ α γ hi t]
    rw [hconst, PMF.bind_const]

end Probability

end Cslib.Crypto.BGWBroadcastEnc
