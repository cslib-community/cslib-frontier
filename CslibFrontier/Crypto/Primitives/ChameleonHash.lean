/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PedersenCommitment
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Trapdoor Chameleon Hash Functions and Discrete-Log Instantiation

This module formalizes trapdoor chameleon hash functions following Krawczyk and Rabin (NDSS 2000),
together with their discrete-logarithm instantiation over any `PrimeOrderGroupFamily` (`#5829`):

1. **Generic `ChameleonHash` interface (`ChameleonHash`, `ChameleonHash.forgeEquiv`):**
   A keyed deterministic hash `hash : Key → Msg → Rand → Out` paired with a trapdoor collision
   algorithm `forge : Trapdoor → Msg → Rand → Msg → Rand` and key validity relation `ValidKey`.
   Whenever `forge` satisfies identity on equal messages (`forge_self`) and composition across
   rewrites (`forge_comp`), fixing `(pk, sk)` (`ValidKey pk sk`) and `(m, m')` makes
   `r ↦ forge sk m r m'` an equivalence `Rand ≃ Rand` (`ChameleonHash.forgeEquiv`).
   - **Exact trapdoor indistinguishability (`ChameleonHash.eval_forge_pair_eq`,
     `ChameleonHash.eval_hash_eq_of_validKey`):** for uniform `r : Rand`, the forged pair
     `(hash pk m r, forge sk m r m')` has the exact same `PMF` as `(hash pk m' r', r')`,
     and marginal digests are identically distributed across all messages.
   - **Chameleon hash-and-sign invariance (`ChameleonHash.eval_hashAndSign_forge_eq`):**
     applying any randomized signer `sign : Out → ProbComp Sig` to `hash pk m r` and trapdoor
     rewriting `(m, r) → (m', forge sk m r m')` yields the identical joint `(digest, σ, randomness)`
     distribution as signing `hash pk m' r'` directly.
2. **Discrete-log instantiation (`dlChameleonForge`, `dlChameleonHash`, `dlChameleonKeyGen`):**
   Over any `F : PrimeOrderGroupFamily` and group description `d : F.Desc`, instantiates
   `ChameleonHash` reusing `F.pedersenCommit d` (`m • g + r • pk`) directly without duplicating
   commitment arithmetic, with trapdoor `sk : ZMod (F.order d)` (`ValidKey pk sk` requiring `sk ≠ 0`
   and `sk • g = pk`) and `dlChameleonForge (F.order d) sk m r m' = r + (m - m') * sk⁻¹`.
   - **Key generation & uniqueness (`mem_support_dlChameleonKeyGen`, `dlChameleonForge_unique`):**
     every `(pk, sk)` in the support of `dlChameleonKeyGen` satisfies `ValidKey pk sk`, and for any
     `ValidKey pk sk`, `dlChameleonForge` is the unique randomness colliding `m'` with `(m, r)`.
   - **Collision-to-discrete-log extraction (`ne_of_dlChameleon_collision`,
     `extractTrapdoor_of_dlChameleon_collision`, `extractTrapdoor_eq_of_dlChameleon_collision`):**
     reusing `F.ne_of_pedersenCommit_eq` and `F.inv_mul_eq_of_pedersenCommit_eq` from
     `PedersenCommitment`, any collision `(m, r) ≠ (m', r')` under `pk` forces `r' ≠ r` and yields
     `((m - m') * (r' - r)⁻¹) • g = pk` (and `m ≠ m'` whenever `pk ≠ 0`).
   - **Zero-key boundary (`dlChameleonHash_zeroKey_collapse`):** for `sk = 0` (`pk = 0`), distinct
     randomnesses on the same message trivially collide without a trapdoor, while no randomness can
     equate digests of two distinct messages.

## Scope

This module models algebraic and `PMF`/`ProbComp` properties of Krawczyk–Rabin chameleon hashes over
prime-order groups (`#5829`), directly reusing `F.pedersenCommit` and its discrete-log binding
extraction from `CslibFrontier.Crypto.Computational.PedersenCommitment` ([Pedersen1991], Section 3;
[BonehShoup2023], Section 10.6.1). Computational PPT collision-resistance reductions from
`TwoStage` / `WordAdversary` to `DiscreteLog` follow `F.pedersenToDL` and are not duplicated here.

## References

* H. Krawczyk, T. Rabin, *Chameleon Hashing and Signatures*, NDSS 2000.
* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991], Section 3, Theorem 3.1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.6.1.
-/

@[expose] public section

namespace Cslib.Crypto

open Cslib.Probability

/-! ### 1. Generic trapdoor chameleon hash interface -/

/-- Generic trapdoor chameleon hash function with evaluation `hash`, trapdoor collision finder
`forge`, and key-trapdoor validity relation `ValidKey`. -/
structure ChameleonHash (Key Trapdoor Msg Rand Out : Type*) where
  /-- Deterministic chameleon hash evaluation `H(pk, m, r)`. -/
  hash : Key → Msg → Rand → Out
  /-- Trapdoor collision finder `Forge(sk, m, r, m')` producing `r'`. -/
  forge : Trapdoor → Msg → Rand → Msg → Rand
  /-- Consistency condition relating public evaluation key `pk` and trapdoor `sk`. -/
  ValidKey : Key → Trapdoor → Prop
  /-- Forged randomness `r' = forge sk m r m'` satisfies `hash pk m' r' = hash pk m r`. -/
  hash_forge : ∀ {pk sk}, ValidKey pk sk → ∀ m r m',
    hash pk m' (forge sk m r m') = hash pk m r
  /-- Forging to the same message acts as the identity on randomness. -/
  forge_self : ∀ {pk sk}, ValidKey pk sk → ∀ m r,
    forge sk m r m = r
  /-- Rewriting `(m, r) → m' → m''` via `forge` equals rewriting directly `(m, r) → m''`. -/
  forge_comp : ∀ {pk sk}, ValidKey pk sk → ∀ m r m' m'',
    forge sk m' (forge sk m r m') m'' = forge sk m r m''

namespace ChameleonHash

/-- Under a valid key-trapdoor pair `(pk, sk)`, mapping `r ↦ ch.forge sk m r m'` is a bijection on
`Rand` with inverse `r' ↦ ch.forge sk m' r' m`. -/
def forgeEquiv {Key Trapdoor Msg Rand Out : Type*}
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    {pk : Key} {sk : Trapdoor} (hkey : ch.ValidKey pk sk) (m m' : Msg) : Rand ≃ Rand where
  toFun r := ch.forge sk m r m'
  invFun r' := ch.forge sk m' r' m
  left_inv r := (ch.forge_comp hkey m r m' m).trans (ch.forge_self hkey m r)
  right_inv r' := (ch.forge_comp hkey m' r' m m').trans (ch.forge_self hkey m' r')

/-- **Exact trapdoor indistinguishability**: for a valid `(pk, sk)` and any messages `m, m'`, the
joint `(digest, forged randomness)` distribution under uniform `r` equals the fresh
`(digest', fresh randomness')` distribution under uniform `r'`. -/
theorem eval_forge_pair_eq {Key Trapdoor Msg Rand Out : Type*}
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    [Fintype Rand] [Nonempty Rand]
    {pk : Key} {sk : Trapdoor} (hkey : ch.ValidKey pk sk) (m m' : Msg) :
    (PMF.uniformOfFintype Rand).map (fun r => (ch.hash pk m r, ch.forge sk m r m')) =
      (PMF.uniformOfFintype Rand).map (fun r' => (ch.hash pk m' r', r')) := by
  have hcomp :
      (fun r : Rand => (ch.hash pk m r, ch.forge sk m r m')) =
        (fun r' : Rand => (ch.hash pk m' r', r')) ∘ ch.forgeEquiv hkey m m' := by
    funext r
    simp only [Function.comp_apply, forgeEquiv, Equiv.coe_fn_mk]
    rw [ch.hash_forge hkey m r m']
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv]

/-- **Marginal hiding / semantic uniformity across messages**: for any valid `(pk, sk)`, uniform
randomness produces identically distributed digests for any two messages `m, m'`. -/
theorem eval_hash_eq_of_validKey {Key Trapdoor Msg Rand Out : Type*}
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    [Fintype Rand] [Nonempty Rand]
    {pk : Key} {sk : Trapdoor} (hkey : ch.ValidKey pk sk) (m m' : Msg) :
    (PMF.uniformOfFintype Rand).map (ch.hash pk m) =
      (PMF.uniformOfFintype Rand).map (ch.hash pk m') := by
  have hfst := congrArg (PMF.map Prod.fst) (ch.eval_forge_pair_eq hkey m m')
  simpa only [PMF.map_comp, Function.comp_def] using hfst

/-- **Chameleon hash-and-sign indistinguishability**: signing `digest = ch.hash pk m r` with any
randomized signer `sign : Out → ProbComp Sig` and rewriting `(m, r) → (m', ch.forge sk m r m')`
yields the identical joint `(digest, σ, randomness)` law as signing `ch.hash pk m' r'` directly on
fresh uniform `r'`. -/
theorem eval_hashAndSign_forge_eq {Key Trapdoor Msg Rand Out Sig : Type}
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    [Fintype Rand] [Nonempty Rand]
    {pk : Key} {sk : Trapdoor} (hkey : ch.ValidKey pk sk)
    (sign : Out → ProbComp Sig) (m m' : Msg) :
    (ProbComp.eval do
      let r ← ProbComp.uniform Rand
      let digest := ch.hash pk m r
      let σ ← sign digest
      return (digest, σ, ch.forge sk m r m')) =
    (ProbComp.eval do
      let r' ← ProbComp.uniform Rand
      let digest := ch.hash pk m' r'
      let σ ← sign digest
      return (digest, σ, r')) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  have heq :
      (fun r : Rand =>
          (ProbComp.eval (sign (ch.hash pk m r))).bind fun σ =>
            PMF.pure (ch.hash pk m r, σ, ch.forge sk m r m')) =
        fun r : Rand =>
          (ProbComp.eval (sign (ch.hash pk m' (ch.forgeEquiv hkey m m' r)))).bind fun σ =>
            PMF.pure
              (ch.hash pk m' (ch.forgeEquiv hkey m m' r), σ, ch.forgeEquiv hkey m m' r) := by
    funext r
    simp only [forgeEquiv, Equiv.coe_fn_mk]
    rw [ch.hash_forge hkey m r m']
  rw [heq]
  exact Cslib.Probability.PMF.uniformOfFintype_bind_equiv (ch.forgeEquiv hkey m m')
    (fun r' : Rand =>
      (ProbComp.eval (sign (ch.hash pk m' r'))).bind fun σ => PMF.pure (ch.hash pk m' r', σ, r'))

end ChameleonHash

/-! ### 2. Discrete-log Krawczyk–Rabin chameleon hash over `PrimeOrderGroupFamily` -/

namespace PrimeOrderGroupFamily

/-- Discrete-log trapdoor collision formula `r' = r + (m - m') * sk⁻¹` modulo `q`. -/
def dlChameleonForge (q : ℕ) (sk m r m' : ZMod q) : ZMod q :=
  r + (m - m') * sk⁻¹

/-- Discrete-log chameleon hash over a `PrimeOrderGroupFamily` `F` at group `d : F.Desc`,
reusing `F.pedersenCommit d` (`m • g + r • pk`) directly. -/
def dlChameleonHash (F : PrimeOrderGroupFamily) (d : F.Desc) :
    ChameleonHash (F.Carrier d) (ZMod (F.order d)) (ZMod (F.order d))
      (ZMod (F.order d)) (F.Carrier d) where
  hash := F.pedersenCommit d
  forge := dlChameleonForge (F.order d)
  ValidKey pk sk := sk ≠ 0 ∧ sk • F.generator d = pk
  hash_forge := by
    intro pk sk hkey m r m'
    rcases hkey with ⟨hsk, hpk⟩
    subst hpk
    rw [F.pedersenCommit_smul_generator, F.pedersenCommit_smul_generator, dlChameleonForge]
    have hmul : (m' + (r + (m - m') * sk⁻¹) * sk) = m + r * sk := by
      calc m' + (r + (m - m') * sk⁻¹) * sk
          = m' + r * sk + (m - m') * (sk⁻¹ * sk) := by ring
        _ = m' + r * sk + (m - m') * 1 := by rw [inv_mul_cancel₀ hsk]
        _ = m + r * sk := by ring
    rw [hmul]
  forge_self := by
    intro _ _ _ m r
    simp [dlChameleonForge]
  forge_comp := by
    intro _ _ _ m r m' m''
    simp only [dlChameleonForge]
    ring

/-- **Uniqueness of forged randomness**: under a valid key-trapdoor pair `pk = sk • g` (`sk ≠ 0`),
`dlChameleonForge` is the unique randomness colliding `m'` with `(m, r)`. -/
theorem dlChameleonForge_unique (F : PrimeOrderGroupFamily) (d : F.Desc)
    {pk : F.Carrier d} {sk : ZMod (F.order d)}
    (hkey : (F.dlChameleonHash d).ValidKey pk sk)
    {m r m' r' : ZMod (F.order d)}
    (heq : (F.dlChameleonHash d).hash pk m' r' = (F.dlChameleonHash d).hash pk m r) :
    r' = dlChameleonForge (F.order d) sk m r m' := by
  rcases hkey with ⟨hsk, hpk⟩
  subst hpk
  have hmod := (F.pedersenCommit_smul_generator_eq_iff d sk m' r' m r).mp heq
  have hdiff : (r' - r) * sk = m - m' := by
    linear_combination hmod
  calc r' = r + (r' - r) * (sk * sk⁻¹) := by rw [mul_inv_cancel₀ hsk, mul_one, add_sub_cancel]
    _ = r + ((r' - r) * sk) * sk⁻¹ := by ring
    _ = dlChameleonForge (F.order d) sk m r m' := by rw [hdiff]; rfl

/-- Honest discrete-log chameleon key generation: samples a uniform nonzero trapdoor
`sk ← $ᵗ (ZMod (F.order d))ˣ` and returns `(sk.val • g, sk.val)`. -/
noncomputable def dlChameleonKeyGen (F : PrimeOrderGroupFamily) (d : F.Desc) :
    ProbComp (F.Carrier d × ZMod (F.order d)) := do
  let sk ← ProbComp.uniform (ZMod (F.order d))ˣ
  return (sk.val • F.generator d, sk.val)

/-- Every key pair in the support of `dlChameleonKeyGen` satisfies `ValidKey`. -/
theorem mem_support_dlChameleonKeyGen (F : PrimeOrderGroupFamily) (d : F.Desc)
    {kp : F.Carrier d × ZMod (F.order d)}
    (hkp : kp ∈ (ProbComp.eval (F.dlChameleonKeyGen d)).support) :
    (F.dlChameleonHash d).ValidKey kp.fst kp.snd := by
  simp only [dlChameleonKeyGen, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hkp
  rcases hkp with ⟨sk, -, rfl⟩
  exact ⟨sk.ne_zero, rfl⟩

/-- Any collision `(m, r) ≠ (m', r')` under `pk` has distinct randomness `r' ≠ r`, and whenever
`pk ≠ 0` it also forces distinct messages `m ≠ m'` (reusing `F.ne_of_pedersenCommit_eq`). -/
theorem ne_of_dlChameleon_collision (F : PrimeOrderGroupFamily) (d : F.Desc)
    {pk : F.Carrier d} {m r m' r' : ZMod (F.order d)}
    (hne : (m, r) ≠ (m', r'))
    (heq : (F.dlChameleonHash d).hash pk m r = (F.dlChameleonHash d).hash pk m' r') :
    r' ≠ r ∧ (pk ≠ 0 → m ≠ m') := by
  obtain ⟨α, rfl⟩ := F.smul_generator_surjective d pk
  have hr : r' ≠ r := F.ne_of_pedersenCommit_eq hne heq
  refine ⟨hr, fun hpk hm => ?_⟩
  have hmod := (F.pedersenCommit_smul_generator_eq_iff d α m r m' r').mp heq
  rw [hm] at hmod
  have hα : α ≠ 0 := by
    rintro rfl
    exact hpk (zero_smul _ _)
  have hmul : (r - r') * α = 0 := by
    linear_combination hmod
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact hr (sub_eq_zero.mp h0).symm
  · exact hα h0

/-- **Algebraic collision-resistance → discrete-log extraction**: from any collision
`(m, r) ≠ (m', r')` under an arbitrary key `pk : F.Carrier d`, the quotient
`(m - m') * (r' - r)⁻¹` satisfies `r' ≠ r` and equals the discrete logarithm of `pk`
(reusing `F.inv_mul_eq_of_pedersenCommit_eq`). -/
theorem extractTrapdoor_of_dlChameleon_collision (F : PrimeOrderGroupFamily) (d : F.Desc)
    {pk : F.Carrier d} {m r m' r' : ZMod (F.order d)}
    (hne : (m, r) ≠ (m', r'))
    (heq : (F.dlChameleonHash d).hash pk m r = (F.dlChameleonHash d).hash pk m' r') :
    r' ≠ r ∧ ((m - m') * (r' - r)⁻¹) • F.generator d = pk := by
  obtain ⟨α, rfl⟩ := F.smul_generator_surjective d pk
  refine ⟨F.ne_of_pedersenCommit_eq hne heq, ?_⟩
  rw [mul_comm, F.inv_mul_eq_of_pedersenCommit_eq hne heq]

/-- Scalar trapdoor recovery: when `pk = sk • F.generator d`, any collision `(m, r) ≠ (m', r')`
recovers the exact trapdoor `sk = (m - m') * (r' - r)⁻¹`. -/
theorem extractTrapdoor_eq_of_dlChameleon_collision (F : PrimeOrderGroupFamily) (d : F.Desc)
    {sk m r m' r' : ZMod (F.order d)}
    (hne : (m, r) ≠ (m', r'))
    (heq : (F.dlChameleonHash d).hash (sk • F.generator d) m r =
      (F.dlChameleonHash d).hash (sk • F.generator d) m' r') :
    (m - m') * (r' - r)⁻¹ = sk := by
  rw [mul_comm]
  exact F.inv_mul_eq_of_pedersenCommit_eq hne heq

/-- **Zero-trapdoor (`sk = 0`, `pk = 0`) boundary**: when `pk = 0`, every pair of randomness values
on the same message collides trivially without a trapdoor, whereas distinct messages `m ≠ m'` can
never be collided regardless of randomness. -/
theorem dlChameleonHash_zeroKey_collapse (F : PrimeOrderGroupFamily) (d : F.Desc)
    {m m' : ZMod (F.order d)} :
    (∀ r r', (F.dlChameleonHash d).hash 0 m r = (F.dlChameleonHash d).hash 0 m r') ∧
      (m ≠ m' → ∀ r r',
        (F.dlChameleonHash d).hash 0 m r ≠ (F.dlChameleonHash d).hash 0 m' r') := by
  refine ⟨fun r r' => ?_, fun hm r r' h => ?_⟩
  · simp [dlChameleonHash, pedersenCommit]
  · simp only [dlChameleonHash, pedersenCommit, smul_zero, add_zero] at h
    exact hm (F.smul_generator_injective d h)

end PrimeOrderGroupFamily

end Cslib.Crypto
