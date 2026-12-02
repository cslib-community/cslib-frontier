/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Uniform
public import Mathlib.Algebra.Field.ZMod

/-!
# Algebraic Core of Zheng Discrete-Logarithm Signcryption (SDSS1 and SDSS2)

This module formalizes the fixed-group algebraic core of Zheng's discrete-logarithm signcryption
schemes (`SDSS1` and `SDSS2`, Zheng, CRYPTO 1997) over an additive `ZMod q`-module `G` with
distinguished element `g : G` and additive payload group `M` masked as `m + kdf (k • yB)`.

* **Schemes and key recovery (`Ciphertext`, `signcrypt1`/`2`, `recoverKey1`/`2`,
  `unsigncrypt1`/`2`):** sender secret/public key `(xA, xA • g)` and recipient keypair
  `(xB, xB • g)` satisfy exact key-recovery and unsigncryption completeness under prime `q`
  (`Fact q.Prime`) whenever the signature denominator (`r + xA` for `SDSS1`, `1 + xA * r` for
  `SDSS2`) is nonzero.
* **Two-fork sender key extraction:** for any two pairs `(r₁, s₁)` and `(r₂, s₂)` recovering the
  same ephemeral Diffie–Hellman key `recoverKey* g yA xB rᵢ sᵢ` with `xB ≠ 0`, distinct
  parameters (`s₁ ≠ s₂` for `SDSS1`, `s₁ * r₁ ≠ s₂ * r₂` for `SDSS2`, or `r₁ ≠ r₂` with `s₁ ≠ 0`
  and `g ≠ 0`) algebraically extract `xA` satisfying `xA • g = yA` via `extractSK1` / `extractSK2`.
* **Marginal `PMF` ciphertext and ephemeral-key uniformity:** under `[Fact q.Prime]` and
  `Fintype.card G = q` with `yB ≠ 0`, a uniform scalar `k : ZMod q` induces a uniform ephemeral
  key `k • yB : G` (`map_ephemeralKey_uniform`); whenever `kdf (k • yB)` is uniform in finite `M`
  (requiring only `[NeZero q]`), the masked payload `ct` is exact `PMF.uniformOfFintype M` and
  independent of the plaintext `m` (`map_signcrypt1_ct_uniform`, `map_signcrypt2_ct_uniform`).
* **Zero-denominator boundaries:** hitting `H (k • yB) m + xA = 0` (`SDSS1`) or
  `1 + xA * H (k • yB) m = 0` (`SDSS2`) forces `s = 0` and collapses `recoverKey*` to `0`.

## Main definitions

* `Cslib.Crypto.Protocols.Signcryption.Ciphertext`: ciphertext `(ct, r, s)` pairing masked
  payload `ct` with signature scalars `(r, s)`.
* `Cslib.Crypto.Protocols.Signcryption.signcrypt1`,
  `Cslib.Crypto.Protocols.Signcryption.recoverKey1`,
  `Cslib.Crypto.Protocols.Signcryption.unsigncrypt1`: Zheng `SDSS1` encryption-and-signature,
  recipient Diffie–Hellman key recovery, and authenticated decryption.
* `Cslib.Crypto.Protocols.Signcryption.signcrypt2`,
  `Cslib.Crypto.Protocols.Signcryption.recoverKey2`,
  `Cslib.Crypto.Protocols.Signcryption.unsigncrypt2`: Zheng `SDSS2` variant with `1 + xA * r`.
* `Cslib.Crypto.Protocols.Signcryption.extractSK1`,
  `Cslib.Crypto.Protocols.Signcryption.extractSK2`: algebraic two-fork sender secret-key
  extractors for `SDSS1` and `SDSS2`.

## Main results

* `Cslib.Crypto.Protocols.Signcryption.recoverKey1_signcrypt1`,
  `Cslib.Crypto.Protocols.Signcryption.unsigncrypt1_signcrypt1`,
  `Cslib.Crypto.Protocols.Signcryption.recoverKey2_signcrypt2`,
  `Cslib.Crypto.Protocols.Signcryption.unsigncrypt2_signcrypt2`: exact key-recovery and
  unsigncryption completeness under `[Fact q.Prime]` when the signature denominator is nonzero.
* `Cslib.Crypto.Protocols.Signcryption.extractSK1_smul_eq`,
  `Cslib.Crypto.Protocols.Signcryption.extractSK1_smul_eq_of_ne_r`,
  `Cslib.Crypto.Protocols.Signcryption.extractSK2_smul_eq`,
  `Cslib.Crypto.Protocols.Signcryption.extractSK2_smul_eq_of_ne_r`: sender secret-key
  extraction from two same-key transcripts in `SDSS1` and `SDSS2`.
* `Cslib.Crypto.Protocols.Signcryption.recoverKey1_signcrypt1_of_den_eq_zero`,
  `Cslib.Crypto.Protocols.Signcryption.recoverKey2_signcrypt2_of_den_eq_zero`: zero-denominator
  collapse to `s = 0` and recovered key `0`.
* `Cslib.Crypto.Protocols.Signcryption.map_ephemeralKey_uniform`,
  `Cslib.Crypto.Protocols.Signcryption.map_signcrypt1_ct_uniform`,
  `Cslib.Crypto.Protocols.Signcryption.map_signcrypt2_ct_uniform`: marginal `PMF` uniformity of
  the ephemeral key `k • yB` and masked ciphertext component `ct`.

## Scope

* This module captures only the fixed-group algebraic core of `SDSS1` and `SDSS2`.
* `map_ephemeralKey_uniform` and `map_signcrypt*_ct_uniform` express marginal uniformity of `k • yB`
  and `ct` alone (without `(r, s)` in the joint distribution); full IND-CCA2 confidentiality and
  existential unforgeability under Gap Diffie–Hellman / random-oracle assumptions, PPT machine
  encodings, and concrete elliptic-curve or modular-arithmetic parameters are out of scope.
-/

public section

namespace Cslib.Crypto.Protocols.Signcryption

open Cslib.Probability

section Schemes

variable {q : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Signcryption ciphertext pairing a masked payload `ct` with signature scalars `(r, s)`. -/
@[ext] structure Ciphertext (M : Type*) (q : ℕ) where
  /-- Masked plaintext `m + kdf K`. -/
  ct : M
  /-- Hash commitment `H K m`. -/
  r : ZMod q
  /-- Signature scalar `k * (r + xA)⁻¹` (`SDSS1`) or `k * (1 + xA * r)⁻¹` (`SDSS2`). -/
  s : ZMod q

instance [DecidableEq M] : DecidableEq (Ciphertext M q)
  | ⟨ct₁, r₁, s₁⟩, ⟨ct₂, r₂, s₂⟩ =>
      if hct : ct₁ = ct₂ then
        if hr : r₁ = r₂ then
          if hs : s₁ = s₂ then isTrue (by cases hct; cases hr; cases hs; rfl)
          else isFalse fun h => hs (congrArg Ciphertext.s h)
        else isFalse fun h => hr (congrArg Ciphertext.r h)
      else isFalse fun h => hct (congrArg Ciphertext.ct h)

/-- Zheng `SDSS1` signcryption using `s = k * (r + xA)⁻¹`. -/
@[expose] def signcrypt1 [AddCommGroup M] (H : G → M → ZMod q) (kdf : G → M) (yB : G)
    (xA k : ZMod q) (m : M) : Ciphertext M q :=
  ⟨m + kdf (k • yB), H (k • yB) m, k * (H (k • yB) m + xA)⁻¹⟩

/-- Recipient Diffie–Hellman key recovery `(s * xB) • (yA + r • g)` for `SDSS1`. -/
@[expose] def recoverKey1 (g yA : G) (xB r s : ZMod q) : G :=
  (s * xB) • (yA + r • g)

/-- Authenticated decryption for `SDSS1`, returning `some m'` iff `H K' m' = c.r`. -/
@[expose] def unsigncrypt1 [AddCommGroup M] (H : G → M → ZMod q) (kdf : G → M) (g yA : G)
    (xB : ZMod q) (c : Ciphertext M q) : Option M :=
  if H (recoverKey1 g yA xB c.r c.s) (c.ct - kdf (recoverKey1 g yA xB c.r c.s)) = c.r then
    some (c.ct - kdf (recoverKey1 g yA xB c.r c.s))
  else
    none

/-- Zheng `SDSS2` signcryption using `s = k * (1 + xA * r)⁻¹`. -/
@[expose] def signcrypt2 [AddCommGroup M] (H : G → M → ZMod q) (kdf : G → M) (yB : G)
    (xA k : ZMod q) (m : M) : Ciphertext M q :=
  ⟨m + kdf (k • yB), H (k • yB) m, k * (1 + xA * H (k • yB) m)⁻¹⟩

/-- Recipient Diffie–Hellman key recovery `(s * xB) • (g + r • yA)` for `SDSS2`. -/
@[expose] def recoverKey2 (g yA : G) (xB r s : ZMod q) : G :=
  (s * xB) • (g + r • yA)

/-- Authenticated decryption for `SDSS2`, returning `some m'` iff `H K' m' = c.r`. -/
@[expose] def unsigncrypt2 [AddCommGroup M] (H : G → M → ZMod q) (kdf : G → M) (g yA : G)
    (xB : ZMod q) (c : Ciphertext M q) : Option M :=
  if H (recoverKey2 g yA xB c.r c.s) (c.ct - kdf (recoverKey2 g yA xB c.r c.s)) = c.r then
    some (c.ct - kdf (recoverKey2 g yA xB c.r c.s))
  else
    none

/-- Two-fork sender secret-key extractor `(s₁ - s₂)⁻¹ * (s₂ * r₂ - s₁ * r₁)` for `SDSS1`. -/
@[expose] def extractSK1 (r₁ s₁ r₂ s₂ : ZMod q) : ZMod q :=
  (s₁ - s₂)⁻¹ * (s₂ * r₂ - s₁ * r₁)

/-- Two-fork sender secret-key extractor `(s₁ * r₁ - s₂ * r₂)⁻¹ * (s₂ - s₁)` for `SDSS2`. -/
@[expose] def extractSK2 (r₁ s₁ r₂ s₂ : ZMod q) : ZMod q :=
  (s₁ * r₁ - s₂ * r₂)⁻¹ * (s₂ - s₁)

end Schemes

section Completeness

variable {q : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- `SDSS1` recipient key recovery returns `k • (xB • g)` whenever `H (k • (xB • g)) m + xA ≠ 0`
in prime order `q`. -/
theorem recoverKey1_signcrypt1 [AddCommGroup M] [Fact q.Prime] (H : G → M → ZMod q) (kdf : G → M)
    (g : G) (xA xB k : ZMod q) (m : M) (hden : H (k • (xB • g)) m + xA ≠ 0) :
    recoverKey1 g (xA • g) xB (signcrypt1 H kdf (xB • g) xA k m).r
        (signcrypt1 H kdf (xB • g) xA k m).s =
      k • (xB • g) := by
  have hfac :
      k * (H (k • (xB • g)) m + xA)⁻¹ * xB * (xA + H (k • (xB • g)) m) = k * xB := by
    calc
      k * (H (k • (xB • g)) m + xA)⁻¹ * xB * (xA + H (k • (xB • g)) m) =
          k * xB * ((H (k • (xB • g)) m + xA)⁻¹ * (H (k • (xB • g)) m + xA)) := by ring
      _ = k * xB * 1 := by rw [inv_mul_cancel₀ hden]
      _ = k * xB := mul_one _
  rw [recoverKey1, signcrypt1, ← add_smul, smul_smul, hfac, smul_smul]

/-- `SDSS1` unsigncryption recovers `some m` whenever `H (k • (xB • g)) m + xA ≠ 0` in prime
order `q`. -/
theorem unsigncrypt1_signcrypt1 [AddCommGroup M] [Fact q.Prime] (H : G → M → ZMod q) (kdf : G → M)
    (g : G) (xA xB k : ZMod q) (m : M) (hden : H (k • (xB • g)) m + xA ≠ 0) :
    unsigncrypt1 H kdf g (xA • g) xB (signcrypt1 H kdf (xB • g) xA k m) = some m := by
  have hk := recoverKey1_signcrypt1 H kdf g xA xB k m hden
  rw [unsigncrypt1, hk, signcrypt1, add_sub_cancel_right]
  simp only [↓reduceIte]

/-- `SDSS2` recipient key recovery returns `k • (xB • g)` whenever
`1 + xA * H (k • (xB • g)) m ≠ 0` in prime order `q`. -/
theorem recoverKey2_signcrypt2 [AddCommGroup M] [Fact q.Prime] (H : G → M → ZMod q) (kdf : G → M)
    (g : G) (xA xB k : ZMod q) (m : M) (hden : 1 + xA * H (k • (xB • g)) m ≠ 0) :
    recoverKey2 g (xA • g) xB (signcrypt2 H kdf (xB • g) xA k m).r
        (signcrypt2 H kdf (xB • g) xA k m).s =
      k • (xB • g) := by
  have hfac :
      k * (1 + xA * H (k • (xB • g)) m)⁻¹ * xB * (1 + H (k • (xB • g)) m * xA) = k * xB := by
    calc
      k * (1 + xA * H (k • (xB • g)) m)⁻¹ * xB * (1 + H (k • (xB • g)) m * xA) =
          k * xB * ((1 + xA * H (k • (xB • g)) m)⁻¹ * (1 + xA * H (k • (xB • g)) m)) := by ring
      _ = k * xB * 1 := by rw [inv_mul_cancel₀ hden]
      _ = k * xB := mul_one _
  dsimp only [recoverKey2, signcrypt2]
  have hsum : g + (H (k • (xB • g)) m * xA) • g = (1 + H (k • (xB • g)) m * xA) • g := by
    rw [add_smul, one_smul]
  rw [smul_smul (H (k • (xB • g)) m) xA g, hsum, smul_smul, hfac, smul_smul]

/-- `SDSS2` unsigncryption recovers `some m` whenever `1 + xA * H (k • (xB • g)) m ≠ 0` in prime
order `q`. -/
theorem unsigncrypt2_signcrypt2 [AddCommGroup M] [Fact q.Prime] (H : G → M → ZMod q) (kdf : G → M)
    (g : G) (xA xB k : ZMod q) (m : M) (hden : 1 + xA * H (k • (xB • g)) m ≠ 0) :
    unsigncrypt2 H kdf g (xA • g) xB (signcrypt2 H kdf (xB • g) xA k m) = some m := by
  have hk := recoverKey2_signcrypt2 H kdf g xA xB k m hden
  rw [unsigncrypt2, hk, signcrypt2, add_sub_cancel_right]
  simp only [↓reduceIte]

end Completeness

section Extraction

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

private theorem smul_cancel_right_scalar [Fact q.Prime] {x s₁ s₂ : ZMod q} {P Q : G}
    (hx : x ≠ 0) (h : (s₁ * x) • P = (s₂ * x) • Q) :
    s₁ • P = s₂ • Q := by
  have h1 : x⁻¹ * (s₁ * x) = s₁ := by
    calc
      x⁻¹ * (s₁ * x) = s₁ * (x⁻¹ * x) := by ring
      _ = s₁ := by rw [inv_mul_cancel₀ hx, mul_one]
  have h2 : x⁻¹ * (s₂ * x) = s₂ := by
    calc
      x⁻¹ * (s₂ * x) = s₂ * (x⁻¹ * x) := by ring
      _ = s₂ := by rw [inv_mul_cancel₀ hx, mul_one]
  have h' := congrArg (x⁻¹ • ·) h
  simpa only [smul_smul, h1, h2] using h'

private theorem smul_solve_eq [Fact q.Prime] {a b : ZMod q} {y g : G}
    (ha : a ≠ 0) (h : a • y = b • g) :
    (a⁻¹ * b) • g = y := by
  rw [← smul_smul, ← h, smul_smul, inv_mul_cancel₀ ha, one_smul]

private theorem sdss1_lin_relation {g yA : G} {r₁ s₁ r₂ s₂ : ZMod q}
    (h : s₁ • (yA + r₁ • g) = s₂ • (yA + r₂ • g)) :
    (s₁ - s₂) • yA = (s₂ * r₂ - s₁ * r₁) • g := by
  rw [smul_add, smul_add, smul_smul, smul_smul] at h
  rw [sub_smul, sub_smul]
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [h, add_comm])

private theorem sdss2_lin_relation {g yA : G} {r₁ s₁ r₂ s₂ : ZMod q}
    (h : s₁ • (g + r₁ • yA) = s₂ • (g + r₂ • yA)) :
    (s₁ * r₁ - s₂ * r₂) • yA = (s₂ - s₁) • g := by
  rw [smul_add, smul_add, smul_smul, smul_smul] at h
  rw [sub_smul, sub_smul]
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm ((s₁ * r₁) • yA), h, add_comm])

/-- `SDSS1` two-fork extraction: any two pairs `(r₁, s₁)` and `(r₂, s₂)` with `s₁ ≠ s₂` that
recover the same Diffie–Hellman key under `xB ≠ 0` in prime order `q` yield `extractSK1` satisfying
`extractSK1 r₁ s₁ r₂ s₂ • g = yA`. -/
theorem extractSK1_smul_eq [Fact q.Prime] {g yA : G} {xB r₁ s₁ r₂ s₂ : ZMod q}
    (hxB : xB ≠ 0) (hs : s₁ ≠ s₂)
    (heq : recoverKey1 g yA xB r₁ s₁ = recoverKey1 g yA xB r₂ s₂) :
    extractSK1 r₁ s₁ r₂ s₂ • g = yA := by
  exact smul_solve_eq (sub_ne_zero.mpr hs)
    (sdss1_lin_relation (smul_cancel_right_scalar hxB heq))

/-- `SDSS1` two-fork extraction from distinct hash commitments `r₁ ≠ r₂` when `s₁ ≠ 0` and
`g ≠ 0`. -/
theorem extractSK1_smul_eq_of_ne_r [Fact q.Prime] {g yA : G} {xB r₁ s₁ r₂ s₂ : ZMod q}
    (hxB : xB ≠ 0) (hg : g ≠ 0) (hs₁ : s₁ ≠ 0) (hr : r₁ ≠ r₂)
    (heq : recoverKey1 g yA xB r₁ s₁ = recoverKey1 g yA xB r₂ s₂) :
    extractSK1 r₁ s₁ r₂ s₂ • g = yA := by
  have hstep := smul_cancel_right_scalar hxB heq
  refine extractSK1_smul_eq hxB ?_ heq
  intro hs
  subst hs
  have hy := congrArg (s₁⁻¹ • ·) hstep
  simp only [smul_smul, inv_mul_cancel₀ hs₁, one_smul, add_right_inj] at hy
  exact hr (smul_left_injective (ZMod q) hg hy)

/-- `SDSS2` two-fork extraction: any two pairs `(r₁, s₁)` and `(r₂, s₂)` with
`s₁ * r₁ ≠ s₂ * r₂` that recover the same Diffie–Hellman key under `xB ≠ 0` in prime order `q`
yield `extractSK2` satisfying `extractSK2 r₁ s₁ r₂ s₂ • g = yA`. -/
theorem extractSK2_smul_eq [Fact q.Prime] {g yA : G} {xB r₁ s₁ r₂ s₂ : ZMod q}
    (hxB : xB ≠ 0) (hden : s₁ * r₁ ≠ s₂ * r₂)
    (heq : recoverKey2 g yA xB r₁ s₁ = recoverKey2 g yA xB r₂ s₂) :
    extractSK2 r₁ s₁ r₂ s₂ • g = yA := by
  exact smul_solve_eq (sub_ne_zero.mpr hden)
    (sdss2_lin_relation (smul_cancel_right_scalar hxB heq))

/-- `SDSS2` two-fork extraction from distinct hash commitments `r₁ ≠ r₂` when `s₁ ≠ 0` and
`g ≠ 0`. -/
theorem extractSK2_smul_eq_of_ne_r [Fact q.Prime] {g yA : G} {xB r₁ s₁ r₂ s₂ : ZMod q}
    (hxB : xB ≠ 0) (hg : g ≠ 0) (hs₁ : s₁ ≠ 0) (hr : r₁ ≠ r₂)
    (heq : recoverKey2 g yA xB r₁ s₁ = recoverKey2 g yA xB r₂ s₂) :
    extractSK2 r₁ s₁ r₂ s₂ • g = yA := by
  have hrel := sdss2_lin_relation (smul_cancel_right_scalar hxB heq)
  refine extractSK2_smul_eq hxB ?_ heq
  intro hsr
  have hzero : (s₂ - s₁) • g = (0 : ZMod q) • g := by
    rw [← hrel, hsr, sub_self, zero_smul, zero_smul]
  have hs : s₁ = s₂ := (sub_eq_zero.mp (smul_left_injective (ZMod q) hg hzero)).symm
  subst hs
  exact hr (mul_left_cancel₀ hs₁ hsr)

end Extraction

section BoundariesAndUniformity

variable {q : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Zero-denominator collapse in `SDSS1`: when `H (k • yB) m + xA = 0`, the signature scalar `s`
is `0` and `recoverKey1` collapses to `0`. -/
theorem recoverKey1_signcrypt1_of_den_eq_zero [AddCommGroup M] (H : G → M → ZMod q) (kdf : G → M)
    (g yA yB : G) (xA xB k : ZMod q) (m : M) (hden : H (k • yB) m + xA = 0) :
    (signcrypt1 H kdf yB xA k m).s = 0 ∧
      recoverKey1 g yA xB (signcrypt1 H kdf yB xA k m).r (signcrypt1 H kdf yB xA k m).s = 0 := by
  have hs : (signcrypt1 H kdf yB xA k m).s = 0 := by
    rw [signcrypt1, hden, ZMod.inv_zero, mul_zero]
  refine ⟨hs, ?_⟩
  rw [recoverKey1, hs, zero_mul, zero_smul]

/-- Zero-denominator collapse in `SDSS2`: when `1 + xA * H (k • yB) m = 0`, the signature scalar
`s` is `0` and `recoverKey2` collapses to `0`. -/
theorem recoverKey2_signcrypt2_of_den_eq_zero [AddCommGroup M] (H : G → M → ZMod q) (kdf : G → M)
    (g yA yB : G) (xA xB k : ZMod q) (m : M) (hden : 1 + xA * H (k • yB) m = 0) :
    (signcrypt2 H kdf yB xA k m).s = 0 ∧
      recoverKey2 g yA xB (signcrypt2 H kdf yB xA k m).r (signcrypt2 H kdf yB xA k m).s = 0 := by
  have hs : (signcrypt2 H kdf yB xA k m).s = 0 := by
    rw [signcrypt2, hden, ZMod.inv_zero, mul_zero]
  refine ⟨hs, ?_⟩
  rw [recoverKey2, hs, zero_mul, zero_smul]

/-- Marginal `PMF` uniformity of the ephemeral Diffie–Hellman key `k • yB`: for prime `q` and
`Fintype.card G = q` with `yB ≠ 0`, a uniform scalar `k : ZMod q` maps to `PMF.uniformOfFintype G`.
-/
theorem map_ephemeralKey_uniform [Fact q.Prime] [Fintype G] {yB : G}
    (hcard : Fintype.card G = q) (hyB : yB ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map (· • yB) = PMF.uniformOfFintype G := by
  have hbij : Function.Bijective (fun k : ZMod q => k • yB) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨smul_left_injective (ZMod q) hyB, by rw [ZMod.card, hcard]⟩
  exact PMF.uniformOfFintype_map_addHom
    ⟨⟨(· • yB), zero_smul (ZMod q) yB⟩, fun a b => add_smul a b yB⟩ hbij.surjective

private theorem map_masked_kdf_uniform [NeZero q] [AddCommGroup M] [Fintype M] (kdf : G → M)
    (yB : G) (m : M)
    (hkdf : (PMF.uniformOfFintype (ZMod q)).map (fun k => kdf (k • yB)) =
      PMF.uniformOfFintype M) :
    (PMF.uniformOfFintype (ZMod q)).map (fun k => m + kdf (k • yB)) =
      PMF.uniformOfFintype M := by
  change (PMF.uniformOfFintype (ZMod q)).map ((m + ·) ∘ fun k => kdf (k • yB)) =
    PMF.uniformOfFintype M
  rw [← PMF.map_comp, hkdf, PMF.uniformOfFintype_map_add_left]

/-- Marginal `PMF` ciphertext-body confidentiality for `SDSS1`: for any modulus `q ≠ 0`, if
`kdf (k • yB)` is uniform in finite `M`, then `(signcrypt1 H kdf yB xA k m).ct` is exact
`PMF.uniformOfFintype M` (independent of `m`). -/
theorem map_signcrypt1_ct_uniform [NeZero q] [AddCommGroup M] [Fintype M] (H : G → M → ZMod q)
    (kdf : G → M) (yB : G) (xA : ZMod q) (m : M)
    (hkdf : (PMF.uniformOfFintype (ZMod q)).map (fun k => kdf (k • yB)) =
      PMF.uniformOfFintype M) :
    (PMF.uniformOfFintype (ZMod q)).map (fun k => (signcrypt1 H kdf yB xA k m).ct) =
      PMF.uniformOfFintype M :=
  map_masked_kdf_uniform kdf yB m hkdf

/-- Marginal `PMF` ciphertext-body confidentiality for `SDSS2`: for any modulus `q ≠ 0`, if
`kdf (k • yB)` is uniform in finite `M`, then `(signcrypt2 H kdf yB xA k m).ct` is exact
`PMF.uniformOfFintype M` (independent of `m`). -/
theorem map_signcrypt2_ct_uniform [NeZero q] [AddCommGroup M] [Fintype M] (H : G → M → ZMod q)
    (kdf : G → M) (yB : G) (xA : ZMod q) (m : M)
    (hkdf : (PMF.uniformOfFintype (ZMod q)).map (fun k => kdf (k • yB)) =
      PMF.uniformOfFintype M) :
    (PMF.uniformOfFintype (ZMod q)).map (fun k => (signcrypt2 H kdf yB xA k m).ct) =
      PMF.uniformOfFintype M :=
  map_masked_kdf_uniform kdf yB m hkdf

end BoundariesAndUniformity

end Cslib.Crypto.Protocols.Signcryption
