/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Experiment
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Uniform

/-!
# Ring Signatures (CDS Additive-Challenge & AOS Cyclic-Chain)

This module formalizes the algebraic completeness and exact unconditional `PMF` signer-ambiguity
(anonymity) core of Schnorr-type ring signatures over an additive `ZMod q`-module `G` with
generator `g : G` and ring of public keys `ring : Fin n → G`:
1. **CDS-style additive-challenge ring signatures** (Cramer, Damgård, and Schoenmakers, CRYPTO
   1994), using `RingSig G q n` (`commit`, `chal`, `resp`) with verifier equation
   `∑ i, sig.chal i = H ring m sig.commit`.
2. **AOS cyclic-chain ring signatures** (Abe, Ohkubo, and Suzuki, ASIACRYPT 2002), using
   `CyclicSig q n` (`c0`, `resp`) whose closing challenge walks cyclically around `Fin n` via
   `H_chain ring m (s_i • g - c_i • ring i)`, reducing signature size from `n` commitments, `n`
   challenges, and `n` responses to a single seed challenge `c0` plus `n` responses.

## Scope

This module formalizes:
1. **CDS-style ring signing and verification** (`RingSig`, `verify`, `sign`, `signDist`): exact
   completeness (`verify_sign`), single-member `n = 1` Schnorr specialization (`verify_finOne_iff`),
   and exact unconditional zero-ROM `PMF` signer ambiguity (`eval_signDist_eq`) proving that any
   two signers `π₁, π₂ : Fin n` whose ring elements satisfy `ring i = sks i • g` induce the exact
   same `PMF (RingSig G q n)` for **any fixed** function `H`.
2. **AOS cyclic-chain signing and verification** (`CyclicSig`, `aosStep`, `aosWalk`,
   `aosVerify`, `aosSign`, `aosSignDist`): exact completeness (`aosVerify_aosSign`) for arbitrary
   signer index `π : Fin n` and exact unconditional zero-ROM `PMF` signer ambiguity
   (`eval_aosSignDist_eq`) whenever `ring i = sks i • g` for every member.

Computational unforgeability (forking lemma, random-oracle extraction, discrete logarithm
hardness), linkability, and PPT encodings are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.AOSRingSig.RingSig`: CDS-style Schnorr ring signature structure
  `(commit, chal, resp)`.
* `Cslib.Crypto.Protocols.AOSRingSig.verify`,
  `Cslib.Crypto.Protocols.AOSRingSig.sign`,
  `Cslib.Crypto.Protocols.AOSRingSig.signDist`: CDS-style verification, signing, and uniform
  coin distribution.
* `Cslib.Crypto.Protocols.AOSRingSig.CyclicSig`: compact AOS cyclic-chain ring signature
  `(c0, resp)`.
* `Cslib.Crypto.Protocols.AOSRingSig.aosStep`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosWalk`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosVerify`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosSign`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosSignDist`: AOS cyclic-chain verification, signing, and
  uniform coin distribution.

## Main results

* `Cslib.Crypto.Protocols.AOSRingSig.verify_sign`: exact completeness of CDS-style ring signing.
* `Cslib.Crypto.Protocols.AOSRingSig.verify_finOne_iff`: single-member `n = 1` degeneracy reducing
  ring verification to standard Schnorr verification.
* `Cslib.Crypto.Protocols.AOSRingSig.eval_signDist_eq`: unconditional zero-ROM `PMF` signer
  ambiguity for CDS-style ring signatures.
* `Cslib.Crypto.Protocols.AOSRingSig.aosVerify_aosSign`: exact completeness of AOS cyclic-chain
  ring signing for all `π : Fin n`.
* `Cslib.Crypto.Protocols.AOSRingSig.eval_aosSignDist_eq`: unconditional zero-ROM `PMF` signer
  ambiguity for AOS cyclic-chain ring signatures.

Note: for the empty ring `n = 0`, `aosVerify` reduces vacuously to `c0 = c0`; and `aosStep`
uses a single shared chain hash `H` across all ring positions rather than a position-indexed
hash (which leaves the unconditional signer-ambiguity theorem unchanged).
-/

public section

namespace Cslib.Crypto.Protocols.AOSRingSig

open Cslib.Probability

/-- CDS-style Schnorr ring signature over `n` public keys with commitments `commit`, per-member
challenges `chal`, and responses `resp`. -/
@[ext]
structure RingSig (G : Type*) (q n : ℕ) where
  /-- Per-member Schnorr commitments `R_i`. -/
  commit : Fin n → G
  /-- Per-member challenges `c_i` summing to `H ring m commit`. -/
  chal : Fin n → ZMod q
  /-- Per-member responses `s_i`. -/
  resp : Fin n → ZMod q

/-- Handwritten `DecidableEq` for `RingSig` so downstream `decide` proofs evaluate transparently. -/
instance instDecidableEqRingSig {G : Type*} {q n : ℕ} [DecidableEq G] :
    DecidableEq (RingSig G q n)
  | ⟨r₁, c₁, s₁⟩, ⟨r₂, c₂, s₂⟩ =>
    if hr : r₁ = r₂ then
      if hc : c₁ = c₂ then
        if hs : s₁ = s₂ then isTrue (by cases hr; cases hc; cases hs; rfl)
        else isFalse (fun h => hs (congrArg RingSig.resp h))
      else isFalse (fun h => hc (congrArg RingSig.chal h))
    else isFalse (fun h => hr (congrArg RingSig.commit h))

/-- Compact AOS cyclic-chain Schnorr ring signature storing a single seed challenge `c0` and `n`
scalar responses `resp`. -/
@[ext]
structure CyclicSig (q n : ℕ) where
  /-- Seed challenge entering index `0` of the cyclic ring. -/
  c0 : ZMod q
  /-- Per-member responses `s_i`. -/
  resp : Fin n → ZMod q

/-- Handwritten `DecidableEq` for `CyclicSig` so downstream `decide` proofs evaluate
transparently. -/
instance instDecidableEqCyclicSig {q n : ℕ} : DecidableEq (CyclicSig q n)
  | ⟨c₁, s₁⟩, ⟨c₂, s₂⟩ =>
    if hc : c₁ = c₂ then
      if hs : s₁ = s₂ then isTrue (by cases hc; cases hs; rfl)
      else isFalse (fun h => hs (congrArg CyclicSig.resp h))
    else isFalse (fun h => hc (congrArg CyclicSig.c0 h))

section CDS

variable {q n : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- CDS-style `n`-member Schnorr ring verification predicate: every index `i` satisfies
`s_i • g = R_i + c_i • ring i` and the challenges sum to `H ring m R`. -/
@[expose] def verify (g : G) (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (sig : RingSig G q n) : Prop :=
  (∀ i : Fin n, sig.resp i • g = sig.commit i + sig.chal i • ring i) ∧
    ∑ i : Fin n, sig.chal i = H ring m sig.commit

/-- Handwritten `Decidable` instance for `verify`. -/
instance instDecidableVerify {g : G}
    {H : (Fin n → G) → M → (Fin n → G) → ZMod q} {ring : Fin n → G} {m : M}
    {sig : RingSig G q n} [DecidableEq G] :
    Decidable (verify g H ring m sig) :=
  inferInstanceAs (Decidable ((∀ i : Fin n, sig.resp i • g = sig.commit i + sig.chal i • ring i) ∧
    ∑ i : Fin n, sig.chal i = H ring m sig.commit))

/-- CDS-style commitment vector for signer `π` with nonce `r` and simulated transcripts. -/
@[expose] def signCommit (g : G) (ring : Fin n → G) (π : Fin n) (r : ZMod q)
    (cSim sSim : {i : Fin n // i ≠ π} → ZMod q) : Fin n → G :=
  fun i => if hi : i = π then r • g else sSim ⟨i, hi⟩ • g - cSim ⟨i, hi⟩ • ring i

/-- CDS-style challenge at the signer's index `π`, closing the sum to `H ring m commit`. -/
@[expose] def signChalPi (g : G) (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (π : Fin n) (r : ZMod q)
    (cSim sSim : {i : Fin n // i ≠ π} → ZMod q) : ZMod q :=
  H ring m (signCommit g ring π r cSim sSim) - ∑ j : {j : Fin n // j ≠ π}, cSim j

/-- CDS-style ring signing for signer index `π : Fin n` with secret key `sk`, fresh nonce `r`,
and simulated challenge/response pairs `(cSim, sSim)` on `{i : Fin n // i ≠ π}`. -/
@[expose] def sign (g : G) (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (π : Fin n) (sk r : ZMod q)
    (cSim sSim : {i : Fin n // i ≠ π} → ZMod q) : RingSig G q n where
  commit := signCommit g ring π r cSim sSim
  chal i := if hi : i = π then signChalPi g H ring m π r cSim sSim else cSim ⟨i, hi⟩
  resp i := if hi : i = π then r + signChalPi g H ring m π r cSim sSim * sk else sSim ⟨i, hi⟩

private theorem sum_if_ne_eq_add (π : Fin n) (cPi : ZMod q)
    (cSim : {i : Fin n // i ≠ π} → ZMod q) :
    (∑ i : Fin n, if hi : i = π then cPi else cSim ⟨i, hi⟩) =
      cPi + ∑ j : {j : Fin n // j ≠ π}, cSim j := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (fun i => if hi : i = π then cPi else cSim ⟨i, hi⟩)
    (Finset.mem_univ π)]
  simp only [↓reduceDIte]
  congr 1
  refine Eq.symm (Finset.sum_bij (s := (Finset.univ : Finset {j : Fin n // j ≠ π}))
    (t := Finset.univ.erase π) (fun j _ => j.val)
    (fun j _ => Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun i hi => ⟨⟨i, (Finset.mem_erase.mp hi).left⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ => by simp only [j.property, ↓reduceDIte]))

/-- **Completeness**: whenever `ring π = sk • g`, `sign` produces a valid signature under `verify`
for every `H`, `r`, `cSim`, and `sSim`. -/
theorem verify_sign (g : G) (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (π : Fin n) {sk : ZMod q} (hsk : ring π = sk • g)
    (r : ZMod q) (cSim sSim : {i : Fin n // i ≠ π} → ZMod q) :
    verify g H ring m (sign g H ring m π sk r cSim sSim) := by
  refine ⟨fun i => ?_, ?_⟩
  · simp only [sign, signCommit]
    by_cases hi : i = π
    · subst hi
      simp only [↓reduceDIte, hsk, add_smul, mul_smul]
    · simp only [hi, ↓reduceDIte, sub_add_cancel]
  · simp only [sign, signChalPi]
    rw [sum_if_ne_eq_add, sub_add_cancel]

/-- **Single-member degeneracy**: when `n = 1`, ring verification collapses to standard single-key
Schnorr verification `sig.chal 0 = H ring m sig.commit` and
`sig.resp 0 • g = sig.commit 0 + sig.chal 0 • ring 0`. -/
theorem verify_finOne_iff (g : G) (H : (Fin 1 → G) → M → (Fin 1 → G) → ZMod q)
    (ring : Fin 1 → G) (m : M) (sig : RingSig G q 1) :
    verify g H ring m sig ↔
      sig.resp 0 • g = sig.commit 0 + sig.chal 0 • ring 0 ∧
        sig.chal 0 = H ring m sig.commit := by
  simp only [verify, Fin.forall_fin_one, Fin.sum_univ_one]

end CDS

section CDSProbability

variable {q n : ℕ} {G M : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Probabilistic CDS-style signing distribution drawing `r`, `cSim`, and `sSim` uniformly from
`ZMod q`. -/
@[expose] noncomputable def signDist [NeZero q] (g : G)
    (H : (Fin n → G) → M → (Fin n → G) → ZMod q) (ring : Fin n → G) (m : M)
    (π : Fin n) (sk : ZMod q) : PMF (RingSig G q n) := do
  let r ← PMF.uniformOfFintype (ZMod q)
  let cSim ← PMF.uniformOfFintype ({i : Fin n // i ≠ π} → ZMod q)
  let sSim ← PMF.uniformOfFintype ({i : Fin n // i ≠ π} → ZMod q)
  return sign g H ring m π sk r cSim sSim

private theorem sign_reparam_roundtrip (g : G) (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (sks : Fin n → ZMod q) (hring : ∀ i, ring i = sks i • g)
    (π₁ π₂ : Fin n) (r : ZMod q) (cSim sSim : {i : Fin n // i ≠ π₁} → ZMod q) :
    sign g H ring m π₂ (sks π₂)
        ((sign g H ring m π₁ (sks π₁) r cSim sSim).resp π₂ -
          (sign g H ring m π₁ (sks π₁) r cSim sSim).chal π₂ * sks π₂)
        (fun j => (sign g H ring m π₁ (sks π₁) r cSim sSim).chal j.val)
        (fun j => (sign g H ring m π₁ (sks π₁) r cSim sSim).resp j.val) =
      sign g H ring m π₁ (sks π₁) r cSim sSim := by
  set sig := sign g H ring m π₁ (sks π₁) r cSim sSim
  have hver := verify_sign g H ring m π₁ (hring π₁) r cSim sSim
  have hcom : signCommit g ring π₂ (sig.resp π₂ - sig.chal π₂ * sks π₂)
      (fun j => sig.chal j.val) (fun j => sig.resp j.val) = sig.commit := by
    funext i
    simp only [signCommit]
    by_cases hi : i = π₂
    · rw [hi]
      simp only [↓reduceDIte, sub_smul, mul_smul, ← hring]
      exact (eq_sub_of_add_eq (hver.left π₂).symm).symm
    · simp only [hi, ↓reduceDIte]
      have hsub := eq_sub_of_add_eq (hver.left i).symm
      exact hsub.symm
  have hcPi : signChalPi g H ring m π₂ (sig.resp π₂ - sig.chal π₂ * sks π₂)
      (fun j => sig.chal j.val) (fun j => sig.resp j.val) = sig.chal π₂ := by
    rw [signChalPi, hcom, ← hver.right]
    have hsum : (∑ i : Fin n, sig.chal i) =
        sig.chal π₂ + ∑ j : {j : Fin n // j ≠ π₂}, sig.chal j.val := by
      have hsub := sum_if_ne_eq_add π₂ (sig.chal π₂) (fun j => sig.chal j.val)
      refine Eq.trans ?_ hsub
      refine Finset.sum_congr rfl fun i _ => ?_
      split <;> simp [*]
    rw [hsum, add_sub_cancel_right]
  ext i
  · exact congrFun hcom i
  · simp only [sign]
    by_cases hi : i = π₂
    · rw [hi]
      simp only [↓reduceDIte, hcPi]
    · simp only [hi, ↓reduceDIte]
  · simp only [sign]
    by_cases hi : i = π₂
    · rw [hi]
      simp only [↓reduceDIte, hcPi, sub_add_cancel]
    · simp only [hi, ↓reduceDIte]

private def reparamEquiv (g : G) (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (sks : Fin n → ZMod q) (hring : ∀ i, ring i = sks i • g)
    (π₁ π₂ : Fin n) :
    (ZMod q × ({i : Fin n // i ≠ π₁} → ZMod q) × ({i : Fin n // i ≠ π₁} → ZMod q)) ≃
      (ZMod q × ({i : Fin n // i ≠ π₂} → ZMod q) × ({i : Fin n // i ≠ π₂} → ZMod q)) where
  toFun := fun (r, cSim, sSim) =>
    ( (sign g H ring m π₁ (sks π₁) r cSim sSim).resp π₂ -
        (sign g H ring m π₁ (sks π₁) r cSim sSim).chal π₂ * sks π₂,
      fun j => (sign g H ring m π₁ (sks π₁) r cSim sSim).chal j.val,
      fun j => (sign g H ring m π₁ (sks π₁) r cSim sSim).resp j.val )
  invFun := fun (r', cSim', sSim') =>
    ( (sign g H ring m π₂ (sks π₂) r' cSim' sSim').resp π₁ -
        (sign g H ring m π₂ (sks π₂) r' cSim' sSim').chal π₁ * sks π₁,
      fun j => (sign g H ring m π₂ (sks π₂) r' cSim' sSim').chal j.val,
      fun j => (sign g H ring m π₂ (sks π₂) r' cSim' sSim').resp j.val )
  left_inv := by
    rintro ⟨r, cSim, sSim⟩
    have hsig := sign_reparam_roundtrip g H ring m sks hring π₁ π₂ r cSim sSim
    dsimp only at hsig ⊢
    rw [hsig]
    refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
    · simp only [sign, ↓reduceDIte, add_sub_cancel_right]
    · simp only [sign, j.property, ↓reduceDIte]
    · simp only [sign, j.property, ↓reduceDIte]
  right_inv := by
    rintro ⟨r', cSim', sSim'⟩
    have hsig := sign_reparam_roundtrip g H ring m sks hring π₂ π₁ r' cSim' sSim'
    dsimp only at hsig ⊢
    rw [hsig]
    refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
    · simp only [sign, ↓reduceDIte, add_sub_cancel_right]
    · simp only [sign, j.property, ↓reduceDIte]
    · simp only [sign, j.property, ↓reduceDIte]

private theorem signDist_eq_map [NeZero q] (g : G)
    (H : (Fin n → G) → M → (Fin n → G) → ZMod q) (ring : Fin n → G) (m : M)
    (π : Fin n) (sk : ZMod q) :
    signDist g H ring m π sk =
      (PMF.uniformOfFintype (ZMod q × ({i : Fin n // i ≠ π} → ZMod q) ×
        ({i : Fin n // i ≠ π} → ZMod q))).map
          (fun (r, cSim, sSim) => sign g H ring m π sk r cSim sSim) := by
  change ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
      (PMF.uniformOfFintype ({i : Fin n // i ≠ π} → ZMod q)).bind fun cSim =>
        (PMF.uniformOfFintype ({i : Fin n // i ≠ π} → ZMod q)).map fun sSim =>
          sign g H ring m π sk r cSim sSim) = _
  simp_rw [Cslib.Probability.PMF.uniformOfFintype_bind_map]

/-- **Unconditional zero-ROM signer ambiguity (anonymity)**: for every ring whose keys all lie in
`⟨g⟩` (`ring i = sks i • g`), every fixed function `H`, every message `m`, and any two signers
`π₁, π₂ : Fin n`, `signDist` produces the exact same `PMF (RingSig G q n)`. -/
theorem eval_signDist_eq [NeZero q] (g : G) (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (sks : Fin n → ZMod q) (hring : ∀ i, ring i = sks i • g)
    (π₁ π₂ : Fin n) :
    signDist g H ring m π₁ (sks π₁) = signDist g H ring m π₂ (sks π₂) := by
  rw [signDist_eq_map, signDist_eq_map]
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv
    (reparamEquiv g H ring m sks hring π₁ π₂), PMF.map_comp]
  congr 1
  funext ⟨r, cSim, sSim⟩
  exact (sign_reparam_roundtrip g H ring m sks hring π₁ π₂ r cSim sSim).symm

end CDSProbability

section AOS

variable {q n : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Single AOS cyclic-chain transition: `c_{i+1} = H_chain ring m (s_i • g - c_i • ring i)`. -/
@[expose] def aosStep (g : G) (H : (Fin n → G) → M → G → ZMod q)
    (ring : Fin n → G) (m : M) (i : Fin n) (c s : ZMod q) : ZMod q :=
  H ring m (s • g - c • ring i)

/-- Fold `aosStep` along an ordered list of ring indices starting from challenge `cInit`. -/
@[expose] def aosWalk (g : G) (H : (Fin n → G) → M → G → ZMod q)
    (ring : Fin n → G) (m : M) (resp : Fin n → ZMod q) (cInit : ZMod q) :
    List (Fin n) → ZMod q
  | [] => cInit
  | i :: rest => aosWalk g H ring m resp (aosStep g H ring m i cInit (resp i)) rest

theorem aosWalk_append (g : G) (H : (Fin n → G) → M → G → ZMod q) (ring : Fin n → G)
    (m : M) (resp : Fin n → ZMod q) (cInit : ZMod q) (l₁ l₂ : List (Fin n)) :
    aosWalk g H ring m resp cInit (l₁ ++ l₂) =
      aosWalk g H ring m resp (aosWalk g H ring m resp cInit l₁) l₂ := by
  induction l₁ generalizing cInit with
  | nil => rfl
  | cons i rest ih => exact ih (aosStep g H ring m i cInit (resp i))

private theorem aosWalk_eq_of_forall_mem (g : G) (H : (Fin n → G) → M → G → ZMod q)
    (ring : Fin n → G) (m : M) {r₁ r₂ : Fin n → ZMod q} {l : List (Fin n)}
    (hagree : ∀ i ∈ l, r₁ i = r₂ i) (cInit : ZMod q) :
    aosWalk g H ring m r₁ cInit l = aosWalk g H ring m r₂ cInit l := by
  induction l generalizing cInit with
  | nil => rfl
  | cons i rest ih =>
    simp only [aosWalk]
    have hi : r₁ i = r₂ i := hagree i List.mem_cons_self
    rw [hi]
    exact ih (fun j hj => hagree j (List.mem_cons_of_mem i hj)) _

/-- AOS cyclic-chain verification: walking `aosStep` around `0, 1, ..., n - 1` starting from
`sig.c0` closes back to `sig.c0`. -/
@[expose] def aosVerify (g : G) (H : (Fin n → G) → M → G → ZMod q)
    (ring : Fin n → G) (m : M) (sig : CyclicSig q n) : Prop :=
  aosWalk g H ring m sig.resp sig.c0 (List.finRange n) = sig.c0

/-- Handwritten `Decidable` instance for `aosVerify`. -/
instance instDecidableAOSVerify {g : G} {H : (Fin n → G) → M → G → ZMod q}
    {ring : Fin n → G} {m : M} {sig : CyclicSig q n} :
    Decidable (aosVerify g H ring m sig) :=
  inferInstanceAs (Decidable (aosWalk g H ring m sig.resp sig.c0 (List.finRange n) = sig.c0))

/-- Response table setting index `π` to `sPi` and delegating `i ≠ π` to `sSim`. -/
@[expose] def aosResp (π : Fin n) (sPi : ZMod q) (sSim : {i : Fin n // i ≠ π} → ZMod q)
    (i : Fin n) : ZMod q :=
  if hi : i = π then sPi else sSim ⟨i, hi⟩

/-- Seed challenge `c0` obtained by walking from `π + 1` to `n - 1` starting at
`H ring m (r • g)`. -/
@[expose] def aosSeedC0 (g : G) (H : (Fin n → G) → M → G → ZMod q) (ring : Fin n → G)
    (m : M) (π : Fin n) (r : ZMod q) (sSim : {i : Fin n // i ≠ π} → ZMod q) : ZMod q :=
  aosWalk g H ring m (aosResp π 0 sSim) (H ring m (r • g)) ((List.finRange n).drop (π.val + 1))

/-- Challenge entering the signer's position `π` obtained by walking from `0` to `π - 1`. -/
@[expose] def aosChalPi (g : G) (H : (Fin n → G) → M → G → ZMod q) (ring : Fin n → G)
    (m : M) (π : Fin n) (r : ZMod q) (sSim : {i : Fin n // i ≠ π} → ZMod q) : ZMod q :=
  aosWalk g H ring m (aosResp π 0 sSim) (aosSeedC0 g H ring m π r sSim)
    ((List.finRange n).take π.val)

/-- AOS cyclic-chain signing for signer `π : Fin n` with secret key `sk`, fresh nonce `r`, and
simulated responses `sSim` on `{i : Fin n // i ≠ π}`: sets `c_{π+1} = H ring m (r • g)`, walks
from `π + 1` to `n - 1` to recover `c0`, walks from `0` to `π - 1` to compute `c_π`, and sets
`s_π = r + c_π * sk`. -/
@[expose] def aosSign (g : G) (H : (Fin n → G) → M → G → ZMod q) (ring : Fin n → G)
    (m : M) (π : Fin n) (sk r : ZMod q) (sSim : {i : Fin n // i ≠ π} → ZMod q) :
    CyclicSig q n where
  c0 := aosSeedC0 g H ring m π r sSim
  resp := aosResp π (r + aosChalPi g H ring m π r sSim * sk) sSim

private theorem finRange_split (π : Fin n) :
    (List.finRange n).take π.val ++ π :: (List.finRange n).drop (π.val + 1) =
      List.finRange n := by
  have hlt : π.val < (List.finRange n).length := by simp
  have hdrop : (List.finRange n).drop π.val = π :: (List.finRange n).drop (π.val + 1) := by
    rw [List.drop_eq_getElem_cons hlt]
    simp
  rw [← hdrop, List.take_append_drop]

private theorem mem_split_ne (π : Fin n) :
    (∀ i ∈ (List.finRange n).take π.val, i ≠ π) ∧
      (∀ i ∈ (List.finRange n).drop (π.val + 1), i ≠ π) := by
  have hnodup : ((List.finRange n).take π.val ++
      π :: (List.finRange n).drop (π.val + 1)).Nodup := by
    rw [finRange_split π]
    exact List.nodup_finRange n
  have hmem := (List.nodup_cons.mp (List.nodup_middle.mp hnodup)).left
  refine ⟨fun i hi heq => hmem ?_, fun i hi heq => hmem ?_⟩
  · subst heq; exact List.mem_append_left _ hi
  · subst heq; exact List.mem_append_right _ hi

/-- **AOS completeness**: whenever `ring π = sk • g`, `aosSign` closes the cycle and satisfies
`aosVerify` for every `π : Fin n`, `H`, `r`, and `sSim`. -/
theorem aosVerify_aosSign (g : G) (H : (Fin n → G) → M → G → ZMod q)
    (ring : Fin n → G) (m : M) (π : Fin n) {sk : ZMod q} (hsk : ring π = sk • g)
    (r : ZMod q) (sSim : {i : Fin n // i ≠ π} → ZMod q) :
    aosVerify g H ring m (aosSign g H ring m π sk r sSim) := by
  rw [aosVerify]
  nth_rw 1 [← finRange_split π]
  rw [aosWalk_append]
  simp only [aosSign, aosSeedC0]
  have hne := mem_split_ne π
  have hbef : aosWalk g H ring m (aosResp π (r + aosChalPi g H ring m π r sSim * sk) sSim)
      (aosWalk g H ring m (aosResp π 0 sSim) (H ring m (r • g))
        ((List.finRange n).drop (π.val + 1)))
      ((List.finRange n).take π.val) =
      aosWalk g H ring m (aosResp π 0 sSim)
        (aosWalk g H ring m (aosResp π 0 sSim) (H ring m (r • g))
          ((List.finRange n).drop (π.val + 1)))
        ((List.finRange n).take π.val) :=
    aosWalk_eq_of_forall_mem g H ring m (fun i hi => by
      simp only [aosResp, hne.left i hi, ↓reduceDIte]) _
  rw [hbef]
  change aosWalk g H ring m (aosResp π (r + aosChalPi g H ring m π r sSim * sk) sSim)
      (aosStep g H ring m π (aosChalPi g H ring m π r sSim)
        (aosResp π (r + aosChalPi g H ring m π r sSim * sk) sSim π))
      ((List.finRange n).drop (π.val + 1)) = _
  simp only [aosStep, aosResp, ↓reduceDIte, hsk, add_smul, mul_smul, add_sub_cancel_right]
  exact aosWalk_eq_of_forall_mem g H ring m (fun i hi => by
    simp only [aosResp, hne.right i hi, ↓reduceDIte]) _

end AOS

section AOSProbability

variable {q n : ℕ} {G M : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Challenge entering index `i : Fin n` during AOS cyclic verification. -/
private def aosChalAt (g : G) (H : (Fin n → G) → M → G → ZMod q) (ring : Fin n → G)
    (m : M) (resp : Fin n → ZMod q) (c0 : ZMod q) (i : Fin n) : ZMod q :=
  aosWalk g H ring m resp c0 ((List.finRange n).take i.val)

/-- Probabilistic AOS cyclic-chain signing distribution drawing `r` and `sSim` uniformly. -/
@[expose] noncomputable def aosSignDist [NeZero q] (g : G)
    (H : (Fin n → G) → M → G → ZMod q) (ring : Fin n → G) (m : M) (π : Fin n)
    (sk : ZMod q) : PMF (CyclicSig q n) := do
  let r ← PMF.uniformOfFintype (ZMod q)
  let sSim ← PMF.uniformOfFintype ({i : Fin n // i ≠ π} → ZMod q)
  return aosSign g H ring m π sk r sSim

private theorem aosSign_reparam_roundtrip (g : G) (H : (Fin n → G) → M → G → ZMod q)
    (ring : Fin n → G) (m : M) (sks : Fin n → ZMod q) (hring : ∀ i, ring i = sks i • g)
    (π₁ π₂ : Fin n) (r : ZMod q) (sSim : {i : Fin n // i ≠ π₁} → ZMod q) :
    aosSign g H ring m π₂ (sks π₂)
        ((aosSign g H ring m π₁ (sks π₁) r sSim).resp π₂ -
          aosChalAt g H ring m (aosSign g H ring m π₁ (sks π₁) r sSim).resp
            (aosSign g H ring m π₁ (sks π₁) r sSim).c0 π₂ * sks π₂)
        (fun j => (aosSign g H ring m π₁ (sks π₁) r sSim).resp j.val) =
      aosSign g H ring m π₁ (sks π₁) r sSim := by
  set sig := aosSign g H ring m π₁ (sks π₁) r sSim
  set cPi2 := aosChalAt g H ring m sig.resp sig.c0 π₂
  have hver : aosVerify g H ring m sig := aosVerify_aosSign g H ring m π₁ (hring π₁) r sSim
  have hne₂ := mem_split_ne π₂
  have hc0 : aosSeedC0 g H ring m π₂ (sig.resp π₂ - cPi2 * sks π₂)
      (fun j => sig.resp j.val) = sig.c0 := by
    simp only [aosSeedC0]
    have hstep : H ring m ((sig.resp π₂ - cPi2 * sks π₂) • g) =
        aosStep g H ring m π₂ cPi2 (sig.resp π₂) := by
      simp only [aosStep, sub_smul, mul_smul, ← hring]
    rw [hstep, aosWalk_eq_of_forall_mem g H ring m (r₂ := sig.resp) (fun i hi => by
      simp only [aosResp, hne₂.right i hi, ↓reduceDIte]) _]
    have hfull := hver
    unfold aosVerify at hfull
    rw [← finRange_split π₂, aosWalk_append] at hfull
    exact hfull
  have hcPi2 : aosChalPi g H ring m π₂ (sig.resp π₂ - cPi2 * sks π₂)
      (fun j => sig.resp j.val) = cPi2 := by
    simp only [aosChalPi, hc0]
    rw [aosWalk_eq_of_forall_mem g H ring m (r₂ := sig.resp) (fun i hi => by
      simp only [aosResp, hne₂.left i hi, ↓reduceDIte]) _]
    rfl
  ext i
  · exact hc0
  · simp only [aosSign, hcPi2]
    by_cases hi : i = π₂
    · rw [hi]
      simp only [aosResp, ↓reduceDIte, sub_add_cancel]
    · simp only [aosResp, hi, ↓reduceDIte]

private def aosReparamEquiv (g : G) (H : (Fin n → G) → M → G → ZMod q)
    (ring : Fin n → G) (m : M) (sks : Fin n → ZMod q) (hring : ∀ i, ring i = sks i • g)
    (π₁ π₂ : Fin n) :
    (ZMod q × ({i : Fin n // i ≠ π₁} → ZMod q)) ≃
      (ZMod q × ({i : Fin n // i ≠ π₂} → ZMod q)) where
  toFun := fun (r, sSim) =>
    ( (aosSign g H ring m π₁ (sks π₁) r sSim).resp π₂ -
        aosChalAt g H ring m (aosSign g H ring m π₁ (sks π₁) r sSim).resp
          (aosSign g H ring m π₁ (sks π₁) r sSim).c0 π₂ * sks π₂,
      fun j => (aosSign g H ring m π₁ (sks π₁) r sSim).resp j.val )
  invFun := fun (r', sSim') =>
    ( (aosSign g H ring m π₂ (sks π₂) r' sSim').resp π₁ -
        aosChalAt g H ring m (aosSign g H ring m π₂ (sks π₂) r' sSim').resp
          (aosSign g H ring m π₂ (sks π₂) r' sSim').c0 π₁ * sks π₁,
      fun j => (aosSign g H ring m π₂ (sks π₂) r' sSim').resp j.val )
  left_inv := by
    rintro ⟨r, sSim⟩
    have hsig := aosSign_reparam_roundtrip g H ring m sks hring π₁ π₂ r sSim
    dsimp only at hsig ⊢
    rw [hsig]
    have hne₁ := mem_split_ne π₁
    have hcPi1 : aosChalAt g H ring m (aosSign g H ring m π₁ (sks π₁) r sSim).resp
        (aosSign g H ring m π₁ (sks π₁) r sSim).c0 π₁ =
        aosChalPi g H ring m π₁ r sSim := by
      simp only [aosChalAt, aosChalPi, aosSign, aosSeedC0]
      exact aosWalk_eq_of_forall_mem g H ring m (fun i hi => by
        simp only [aosResp, hne₁.left i hi, ↓reduceDIte]) _
    refine Prod.ext ?_ (funext fun j => ?_)
    · rw [hcPi1]
      simp only [aosSign, aosResp, ↓reduceDIte, add_sub_cancel_right]
    · simp only [aosSign, aosResp, j.property, ↓reduceDIte]
  right_inv := by
    rintro ⟨r', sSim'⟩
    have hsig := aosSign_reparam_roundtrip g H ring m sks hring π₂ π₁ r' sSim'
    dsimp only at hsig ⊢
    rw [hsig]
    have hne₂ := mem_split_ne π₂
    have hcPi2 : aosChalAt g H ring m (aosSign g H ring m π₂ (sks π₂) r' sSim').resp
        (aosSign g H ring m π₂ (sks π₂) r' sSim').c0 π₂ =
        aosChalPi g H ring m π₂ r' sSim' := by
      simp only [aosChalAt, aosChalPi, aosSign, aosSeedC0]
      exact aosWalk_eq_of_forall_mem g H ring m (fun i hi => by
        simp only [aosResp, hne₂.left i hi, ↓reduceDIte]) _
    refine Prod.ext ?_ (funext fun j => ?_)
    · rw [hcPi2]
      simp only [aosSign, aosResp, ↓reduceDIte, add_sub_cancel_right]
    · simp only [aosSign, aosResp, j.property, ↓reduceDIte]

private theorem aosSignDist_eq_map [NeZero q] (g : G) (H : (Fin n → G) → M → G → ZMod q)
    (ring : Fin n → G) (m : M) (π : Fin n) (sk : ZMod q) :
    aosSignDist g H ring m π sk =
      (PMF.uniformOfFintype (ZMod q × ({i : Fin n // i ≠ π} → ZMod q))).map
        (fun (r, sSim) => aosSign g H ring m π sk r sSim) := by
  change ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
      (PMF.uniformOfFintype ({i : Fin n // i ≠ π} → ZMod q)).map fun sSim =>
        aosSign g H ring m π sk r sSim) = _
  exact Cslib.Probability.PMF.uniformOfFintype_bind_map (aosSign g H ring m π sk)

/-- **AOS unconditional zero-ROM signer ambiguity (anonymity)**: for every ring whose keys all
lie in `⟨g⟩` (`ring i = sks i • g`), every fixed chain hash `H`, every message `m`, and any two
signers `π₁, π₂ : Fin n`, `aosSignDist` produces the exact same `PMF (CyclicSig q n)`. -/
theorem eval_aosSignDist_eq [NeZero q] (g : G) (H : (Fin n → G) → M → G → ZMod q)
    (ring : Fin n → G) (m : M) (sks : Fin n → ZMod q) (hring : ∀ i, ring i = sks i • g)
    (π₁ π₂ : Fin n) :
    aosSignDist g H ring m π₁ (sks π₁) = aosSignDist g H ring m π₂ (sks π₂) := by
  rw [aosSignDist_eq_map, aosSignDist_eq_map]
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv
    (aosReparamEquiv g H ring m sks hring π₁ π₂), PMF.map_comp]
  congr 1
  funext ⟨r, sSim⟩
  exact (aosSign_reparam_roundtrip g H ring m sks hring π₁ π₂ r sSim).symm

end AOSProbability

end Cslib.Crypto.Protocols.AOSRingSig
