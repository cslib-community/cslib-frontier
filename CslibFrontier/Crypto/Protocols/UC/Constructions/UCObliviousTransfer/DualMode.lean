/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Crypto.Computational.CramerShoup.ProjectiveHash
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.UnifFinZMod
import CslibFrontier.Probability.PMF.Uniform

/-!
# Shifted-Key Dual-Mode DDH Cryptosystem for 1-out-of-2 Oblivious Transfer

Defines a shifted-key variant of the dual-mode DDH cryptosystem of
[PeikertVaikuntanathanWaters2008] (Sections 3–5; locator not verified) over
`PrimeOrderGroupFamily`: the exact uniform exponent sampler `pvwUnifExp`, core wire record types
(`PVWCRS`, `PVWRecvMsg`, `PVWCiphertext`,
`PVWSendMsg`), the decryption-mode CRS sampler `pvwRealCRS`, encryption/decryption/choice-
extraction primitives, exact algebraic decryption correctness (`pvw_decrypt_correct`), and
messy-branch message hiding (`pvwEncryptBranch_messy_eq`, via `ProjectiveHash`).

## Protocol overview (additive `ZMod q`-module notation)

Over `F : PrimeOrderGroupFamily` with `desc := d κ`, prime `q := F.order desc`, and generator
`g := F.generator desc`:

* **CRS (`PVWCRS`)**: Triple `(h, u, v)` of encoded group elements beside the fixed generator `g`.
  Real setup `pvwRealCRS` uses *decryption mode* `(α • g, y • g, (α * y) • g)`; the simulator's
  *messy mode* (`C = {1}`) uses `pvwCRSOfExponents` with independent `(α • g, y • g, z • g)`.
* **Receiver key (`pvwChoosePK`)**: Given choice `b` and uniform `r ← ZMod q`, outputs
  `(r • g, r • h)` for `false` and `(r • g + u, r • h + v)` for `true`.
* **Sender encryption (`pvwEncryptBranch`, `pvwEncryptPair`)**: Branch `false` uses `(A, B)` and
  shifted branch `true` uses `(A - u, B - v)`. On branch `j`, draws uniform `s_j, t_j ← ZMod q` and
  outputs `(s_j • g + t_j • h, s_j • A_j + t_j • B_j + encodeBit m_j)` (`false ↦ 0`, `true ↦ g`).
* **Decryption (`pvwDecrypt`)**: Recovers `decodeBit (d_b - r • c_b)`.

## Differences from the source

Compared with the DDH instantiation of [PeikertVaikuntanathanWaters2008] (Sections 3–5; locator
not verified):

1. **Three-word CRS beside fixed `g`**: The CRS stores three words `(h, u, v)` alongside the group
   family's fixed generator `g`, rather than a four-element tuple `(g₀, h₀, g₁, h₁)`.
2. **Shifted receiver key and branch encryption**: Receiver `1` posts `(r • g + u, r • h + v)` for
   `true` (instead of `(g_σ^r, h_σ^r)`), and both branches encrypt under the single base `(g, h)`
   with branch `true` using the shifted key `(A - u, B - v)`. Shifting is essential so that the
   identity public key `(0, 0)` does not make both branches simultaneously decryptable in messy
   mode: setting `D := B - α • A`, branch `false` is decryptable iff `D = 0` and branch `true` iff
   `D = (z - α * y) • g`, so whenever `z ≠ α * y` at most one branch is decryptable for every key,
   `(0, 0)` included.
3. **Additive decryption-mode trapdoors**: In decryption mode (`z = α * y`), the dual trapdoor
   exponents for `(w • g, w • h)` are `w` and `w - y`, rather than `r` and `r / y` (`y ≠ 0`).
4. **Full `ZMod q` exponent domain**: `α`, `y`, and `z` are drawn uniformly over all of `ZMod q`,
   including `y = 0` and `z = α * y`. With probability `1 / q` the real CRS has `y = 0`
   (`u = v = 0`), where the honest key coincides for both choice bits and its exponent decrypts
   both branches; the concrete DDH bounds remain exact because the DDH game draws the same
   exponents, so this `1 / q` collision sits inside the DDH term (while `z = α * y` in messy mode
   contributes the explicit `q⁻¹` term).
5. **Fixed real-world CRS mode**: The real CRS `pvwRealCRS` is always sampled in decryption mode.
6. **Total word decryption without ciphertext validation**: `pvwDecrypt` applies the total word
   operations `PrimeOrderGroupFamily.wordSub` and `pvwDecodeBit` to any `PVWSendMsg` without
   checking group membership, returning a `Bool` and never aborting; only a corrupted receiver's
   public key is validated with `DecodablePrimeOrderGroupFamily.isElem` (in `Protocol.lean`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.pvwUnifExp`: exact uniform exponent sampler on `{0, ..., q - 1}`.
* `Cslib.Crypto.Protocols.UC.PVWCRS`, `Cslib.Crypto.Protocols.UC.PVWRecvMsg`,
  `Cslib.Crypto.Protocols.UC.PVWCiphertext`, `Cslib.Crypto.Protocols.UC.PVWSendMsg`: wire records.
* `Cslib.Crypto.Protocols.UC.pvwCRSOfExponents`, `Cslib.Crypto.Protocols.UC.pvwRealCRS`,
  `Cslib.Crypto.Protocols.UC.pvwDecodeBit`,
  `Cslib.Crypto.Protocols.UC.pvwChoosePK`, `Cslib.Crypto.Protocols.UC.pvwBranchPK`,
  `Cslib.Crypto.Protocols.UC.pvwEncryptBranch`, `Cslib.Crypto.Protocols.UC.pvwEncryptPair`,
  `Cslib.Crypto.Protocols.UC.pvwSampleEncPair`, `Cslib.Crypto.Protocols.UC.pvwDecrypt`,
  `Cslib.Crypto.Protocols.UC.pvwExtractChoice`.
* `Cslib.Crypto.Protocols.UC.pvwClampCRS`, `Cslib.Crypto.Protocols.UC.pvwClampRecvMsg`,
  `Cslib.Crypto.Protocols.UC.pvwClampCiphertext`, `Cslib.Crypto.Protocols.UC.pvwClampSendMsg`:
  record-level word clamping built on `Cslib.Crypto.Protocols.UC.clampWord`.
* `Cslib.Crypto.Protocols.UC.pvwCRS`: fair-coin (`PrimeOrderGroupFamily.sampleExp`) CRS sampler.

## Main results

* `Cslib.Crypto.Protocols.UC.pvw_decrypt_correct`: exact correctness in both modes.
* `Cslib.Crypto.Protocols.UC.pvwEncryptBranch_messy_eq`: word-level messy-branch message hiding.
* `Cslib.Crypto.Protocols.UC.pvwClampRecvMsg_idem`,
  `Cslib.Crypto.Protocols.UC.pvwClampSendMsg_idem`,
  `Cslib.Crypto.Protocols.UC.pvwClampCRS_crsOfExponents`,
  `Cslib.Crypto.Protocols.UC.pvwClampRecvMsg_encode`,
  `Cslib.Crypto.Protocols.UC.pvwClampRecvMsg_choosePK`,
  `Cslib.Crypto.Protocols.UC.pvwClampSendMsg_encryptPair`: clamping invariants on canonical words.
* `Cslib.Crypto.Protocols.UC.advantage_bind_pvwCRS_pvwRealCRS_le`: concrete statistical switching
  bound from `pvwCRS` (`PrimeOrderGroupFamily.sampleExp`) to exact uniform `pvwRealCRS`
  (`pvwUnifExp`).
* `Cslib.Crypto.Protocols.UC.exists_exponents_of_mem_support_pvwCRS`: one-directional support
  characterization for `pvwCRS`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (locator not verified; dual-mode
  cryptosystems, generic UC OT protocol, and DDH instantiation).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability

/-! ### Exact uniform exponent sampling -/

/-- Exact uniform exponent sampler on `{0, ..., q - 1}` (for `q > 0`) via `ProbComp.unifFin`. -/
@[expose] def pvwUnifExp (q : ℕ) : ProbComp ℕ :=
  Fin.val <$> ProbComp.unifFin (q - 1)

/-- Binding against `pvwUnifExp q` rewrites to binding against uniform `ZMod q` via `ZMod.val`. -/
theorem bind_eval_pvwUnifExp {α : Type} (q : ℕ) [NeZero q] (f : ℕ → PMF α) :
    (pvwUnifExp q).eval.bind f = (PMF.uniformOfFintype (ZMod q)).bind fun x => f x.val := by
  rw [pvwUnifExp, ProbComp.eval_map_unifFinVal, PMF.bind_map]; rfl

/-! ### Core wire record types -/

/-- Encoded dual-mode DDH CRS triple `(h, u, v)`. -/
structure PVWCRS : Type where
  /-- Encoded group element `h = α • g`. -/
  h : List Bool
  /-- Encoded group element `u = y • g`. -/
  u : List Bool
  /-- Encoded group element `v = (α * y) • g` (decryption mode) or `z • g` (messy mode). -/
  v : List Bool
  deriving DecidableEq, Repr

/-- Receiver `1`'s first-round OT message `(a, b) = (A, B)`. -/
structure PVWRecvMsg : Type where
  /-- First group-element word `A`. -/
  a : List Bool
  /-- Second group-element word `B`. -/
  b : List Bool
  deriving DecidableEq, Repr

/-- Single-branch dual-mode DDH ciphertext `(c, d)`. -/
structure PVWCiphertext : Type where
  /-- First component `c = s • g + t • h`. -/
  c : List Bool
  /-- Second component `d = s • A_j + t • B_j + encodeBit m_j`. -/
  d : List Bool
  deriving DecidableEq, Repr

/-- Sender `0`'s second-round OT message `(ct₀, ct₁)`. -/
structure PVWSendMsg : Type where
  /-- Branch `false` ciphertext. -/
  ct₀ : PVWCiphertext
  /-- Branch `true` ciphertext. -/
  ct₁ : PVWCiphertext
  deriving DecidableEq, Repr

/-! ### Algebraic primitives and bit encoding -/

/-- Canonical group-element CRS triple `(α • g, y • g, z • g)`. -/
@[expose] def pvwCRSOfExponents (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) : PVWCRS :=
  let g := F.generator desc
  { h := F.encode desc (α • g), u := F.encode desc (y • g), v := F.encode desc (z • g) }

/-- Real (Decryption Mode) CRS sampler: `(α • g, y • g, (α * y) • g)` for uniform `α, y`. -/
@[expose] def pvwRealCRS (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    ProbComp PVWCRS := do
  let desc := d κ
  let α ← pvwUnifExp (F.order desc); let y ← pvwUnifExp (F.order desc)
  let wg := F.encode desc (F.generator desc); let wh := F.smul (desc, α, wg)
  return { h := wh, u := F.smul (desc, y, wg), v := F.smul (desc, y, wh) }

/-- Encode a bit into the prime-order group: `false ↦ 0`, `true ↦ g`. -/
private def pvwEncodeBit (F : PrimeOrderGroupFamily) (desc : F.Desc) (b : Bool) :
    F.Carrier desc :=
  if b then F.generator desc else 0

/-- Decode a group-element word back to `Bool` (`true` iff equal to `encode g`). -/
@[expose] def pvwDecodeBit (F : PrimeOrderGroupFamily) (desc : F.Desc) (w : List Bool) : Bool :=
  decide (w = F.encode desc (F.generator desc))

/-- `pvwDecodeBit` is a left inverse to `F.encode desc ∘ pvwEncodeBit`. -/
private theorem pvwDecodeBit_encodeBit (F : PrimeOrderGroupFamily) (desc : F.Desc) (b : Bool) :
    pvwDecodeBit F desc (F.encode desc (pvwEncodeBit F desc b)) = b := by
  cases b
  · simp only [pvwDecodeBit, pvwEncodeBit, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
    exact fun h => F.generator_ne_zero desc (F.encode_injective desc h).symm
  · simp only [pvwDecodeBit, pvwEncodeBit, ↓reduceIte, decide_true]

/-- Receiver's first-round key generation on choice `b` and exponent `r`. -/
@[expose] def pvwChoosePK (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : PVWCRS)
    (b : Bool) (r : ℕ) : PVWRecvMsg :=
  let rG := F.smul (desc, r, F.encode desc (F.generator desc)); let rH := F.smul (desc, r, crs.h)
  if b then { a := F.add (desc, rG, crs.u), b := F.add (desc, rH, crs.v) } else { a := rG, b := rH }

/-- Shifted branch public key: `(A, B)` for branch `false`, `(A - u, B - v)` for branch `true`. -/
@[expose] def pvwBranchPK (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : PVWCRS)
    (branch : Bool) (pk : PVWRecvMsg) : PVWRecvMsg :=
  if branch then { a := F.wordSub desc pk.a crs.u, b := F.wordSub desc pk.b crs.v } else pk

/-- Encrypt bit `m` on `branch` under `crs` and `pk` using randomness `(s, t)`. -/
@[expose] def pvwEncryptBranch (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : PVWCRS)
    (branch : Bool) (pk : PVWRecvMsg) (s t : ℕ) (m : Bool) : PVWCiphertext :=
  let bpk := pvwBranchPK F desc crs branch pk; let wg := F.encode desc (F.generator desc)
  let c := F.add (desc, F.smul (desc, s, wg), F.smul (desc, t, crs.h))
  let mask := F.add (desc, F.smul (desc, s, bpk.a), F.smul (desc, t, bpk.b))
  { c := c, d := if m then F.add (desc, mask, wg) else mask }

/-- Encrypt both bits of `msgs` on branches `false` and `true`. -/
@[expose] def pvwEncryptPair (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : PVWCRS)
    (pk : PVWRecvMsg) (s₀ t₀ s₁ t₁ : ℕ) (msgs : OTMessages Bool) : PVWSendMsg :=
  { ct₀ := pvwEncryptBranch F desc crs false pk s₀ t₀ msgs.m₀
    ct₁ := pvwEncryptBranch F desc crs true pk s₁ t₁ msgs.m₁ }

/-- Randomized encryption of `msgs` drawing four independent uniform exponents. -/
@[expose] def pvwSampleEncPair (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : PVWCRS)
    (pk : PVWRecvMsg) (msgs : OTMessages Bool) : ProbComp PVWSendMsg := do
  let s₀ ← pvwUnifExp (F.order desc); let t₀ ← pvwUnifExp (F.order desc)
  let s₁ ← pvwUnifExp (F.order desc); let t₁ ← pvwUnifExp (F.order desc)
  return pvwEncryptPair F desc crs pk s₀ t₀ s₁ t₁ msgs


/-- Split the law of `pvwSampleEncPair` into independent branch ciphertexts. -/
theorem eval_pvwSampleEncPair (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (pk : PVWRecvMsg) (msgs : OTMessages Bool) :
    (pvwSampleEncPair F desc crs pk msgs).eval =
      ((PMF.uniformOfFintype (ZMod (F.order desc))).bind fun s₀ =>
        (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun t₀ =>
          PMF.pure (pvwEncryptBranch F desc crs false pk s₀.val t₀.val msgs.m₀)).bind fun ct₀ =>
      ((PMF.uniformOfFintype (ZMod (F.order desc))).bind fun s₁ =>
        (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun t₁ =>
          PMF.pure (pvwEncryptBranch F desc crs true pk s₁.val t₁.val msgs.m₁)).bind fun ct₁ =>
        PMF.pure ⟨ct₀, ct₁⟩ := by
  simp only [pvwSampleEncPair, ProbComp.eval_bind, ProbComp.eval_pure, bind_eval_pvwUnifExp,
    pvwEncryptPair, PMF.bind_bind, PMF.pure_bind]

/-- Decrypt branch `b` of `ct` using discrete-log randomness `r`. -/
@[expose] def pvwDecrypt (F : PrimeOrderGroupFamily) (desc : F.Desc) (b : Bool) (r : ℕ)
    (ct : PVWSendMsg) : Bool :=
  let chosen := if b then ct.ct₁ else ct.ct₀
  pvwDecodeBit F desc (F.wordSub desc chosen.d (F.smul (desc, r, chosen.c)))

/-- Messy-mode choice extractor: `false` iff `pk.b = α • pk.a`, `true` otherwise. -/
@[expose] def pvwExtractChoice (F : PrimeOrderGroupFamily) (desc : F.Desc) (α : ℕ)
    (pk : PVWRecvMsg) : Bool :=
  !(pk.b == F.smul (desc, α, pk.a))

/-- Canonical evaluation law of `pvwRealCRS`. -/
theorem pvwRealCRS_eval (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    (pvwRealCRS F d κ).eval =
      (PMF.uniformOfFintype (ZMod (F.order (d κ)))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order (d κ)))).bind fun y =>
          PMF.pure (pvwCRSOfExponents F (d κ) α y (α * y)) := by
  simp only [pvwRealCRS, ProbComp.eval_bind, ProbComp.eval_pure, bind_eval_pvwUnifExp,
    F.smul_encode, ZMod.natCast_zmod_val, smul_smul, pvwCRSOfExponents, mul_comm]

theorem pvwChoosePK_crsOfExponents (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (b : Bool) (r : ℕ) :
    pvwChoosePK F desc (pvwCRSOfExponents F desc α y z) b r =
      let g := F.generator desc; let ρ : ZMod (F.order desc) := (r : ZMod (F.order desc))
      if b then { a := F.encode desc ((ρ + y) • g), b := F.encode desc ((ρ * α + z) • g) }
      else { a := F.encode desc (ρ • g), b := F.encode desc ((ρ * α) • g) } := by
  cases b <;> simp only [pvwChoosePK, pvwCRSOfExponents, Bool.false_eq_true, ↓reduceIte,
    F.smul_encode, F.add_encode, smul_smul, add_smul]

/-- Explicit group-element form of `pvwChoosePK` in Decryption Mode (`z = α * y`). -/
theorem pvwChoosePK_decMode (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y r : ZMod (F.order desc)) (b : Bool) :
    let w : ZMod (F.order desc) := if b then r + y else r
    pvwChoosePK F desc (pvwCRSOfExponents F desc α y (α * y)) b r.val =
      { a := F.encode desc (w • F.generator desc)
        b := F.encode desc ((α * w) • F.generator desc) } := by
  rw [pvwChoosePK_crsOfExponents]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, ZMod.natCast_zmod_val] <;>
    congr 1 <;> congr 1 <;> congr 1 <;> ring

private theorem pvwEncryptBranch_encode (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (branch : Bool) (A B : F.Carrier desc)
    (s t : ℕ) (m : Bool) :
    let g := F.generator desc
    let σ : ZMod (F.order desc) := (s : ZMod (F.order desc))
    let τ : ZMod (F.order desc) := (t : ZMod (F.order desc))
    let A' := if branch then A - y • g else A
    let B' := if branch then B - z • g else B
    pvwEncryptBranch F desc (pvwCRSOfExponents F desc α y z) branch
        { a := F.encode desc A, b := F.encode desc B } s t m =
      { c := F.encode desc (σ • g + τ • (α • g))
        d := F.encode desc (σ • A' + τ • B' + pvwEncodeBit F desc m) } := by
  cases branch <;> cases m <;>
    simp only [pvwEncryptBranch, pvwBranchPK, pvwCRSOfExponents, pvwEncodeBit,
      F.wordSub_encode, Bool.false_eq_true, ↓reduceIte, F.smul_encode, F.add_encode, add_zero]

/-- **Exact algebraic correctness (both modes):** decrypting branch `b` of `pvwEncryptPair` with
the receiver's exponent `r` always recovers `msgs.select b`, for every CRS `(α • g, y • g, z • g)`
and all exponents `r, s₀, t₀, s₁, t₁`. -/
theorem pvw_decrypt_correct (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (b : Bool) (r s₀ t₀ s₁ t₁ : ℕ) (msgs : OTMessages Bool) :
    let crs := pvwCRSOfExponents F desc α y z
    let pk := pvwChoosePK F desc crs b r
    pvwDecrypt F desc b r (pvwEncryptPair F desc crs pk s₀ t₀ s₁ t₁ msgs) = msgs.select b := by
  let g := F.generator desc; let ρ : ZMod (F.order desc) := (r : ZMod (F.order desc))
  have hbr : ∀ (s t : ℕ) (m : Bool),
      let ct := pvwEncryptBranch F desc (pvwCRSOfExponents F desc α y z) b
        (pvwChoosePK F desc (pvwCRSOfExponents F desc α y z) b r) s t m
      pvwDecodeBit F desc (F.wordSub desc ct.d (F.smul (desc, r, ct.c))) = m := by
    intro s t m
    have hct : pvwEncryptBranch F desc (pvwCRSOfExponents F desc α y z) b
        (pvwChoosePK F desc (pvwCRSOfExponents F desc α y z) b r) s t m =
        { c := F.encode desc (((s : ZMod (F.order desc)) + (t : ZMod (F.order desc)) * α) • g)
          d := F.encode desc ((ρ * ((s : ZMod (F.order desc)) + (t : ZMod (F.order desc)) * α)) • g
            + pvwEncodeBit F desc m) } := by
      rw [pvwChoosePK_crsOfExponents]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, pvwEncryptBranch_encode,
        ← sub_smul, add_sub_cancel_right, smul_smul, ← add_smul] <;>
        exact congrArg (PVWCiphertext.mk _) (congrArg (F.encode desc)
          (congrArg (· + pvwEncodeBit F desc m) (congrArg (· • g) (by ring))))
    dsimp only; rw [hct, F.smul_encode, F.wordSub_encode, smul_smul, add_sub_cancel_left]
    exact pvwDecodeBit_encodeBit F desc m
  cases b <;> [exact hbr s₀ t₀ msgs.m₀; exact hbr s₁ t₁ msgs.m₁]

/-! ### Messy-branch hiding (via `ProjectiveHash`) -/

private theorem messy_branch_uniform (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α : ZMod (F.order desc)) {A B : F.Carrier desc} (hAB : B ≠ α • A) (M : F.Carrier desc) :
    let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
    let g := F.generator desc
    (uQ.bind fun s => uQ.bind fun t => PMF.pure (s • g + t • (α • g), s • A + t • B + M)) =
      (uQ.bind fun x => uQ.bind fun y => PMF.pure (x • g, y • g)) := by
  obtain ⟨a, rfl⟩ := F.smul_generator_surjective desc A
  obtain ⟨b, rfl⟩ := F.smul_generator_surjective desc B
  have hd : b ≠ α * a := fun h0 => hAB (by rw [smul_smul, h0])
  dsimp only; rw [PMF.bind_comm]
  have hstep : ∀ t : ZMod (F.order desc),
      ((PMF.uniformOfFintype (ZMod (F.order desc))).bind fun s =>
        PMF.pure (s • F.generator desc + t • (α • F.generator desc),
          s • (a • F.generator desc) + t • (b • F.generator desc) + M)) =
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun δ =>
        PMF.pure (δ • F.generator desc,
          ProjectiveHash.projHash F desc (δ - α * t) t (a • F.generator desc)
            (b • F.generator desc) + M) := fun t => by
    rw [← PMF.uniformOfFintype_bind_equiv (Equiv.subRight (α * t))]
    exact congrArg _ (funext fun δ => congrArg PMF.pure (Prod.ext
      (ProjectiveHash.projHashAux_fiber_eq F desc α δ t) rfl))
  simp_rw [hstep]; rw [PMF.bind_comm]
  exact congrArg _ (funext fun δ =>
    ProjectiveHash.uniform_projHash_fiber_add F desc hd δ M (fun z =>
      PMF.pure (δ • F.generator desc, z)))

/-- Word-level message independence on a messy branch: encrypting `m` equals encrypting `false`. -/
theorem pvwEncryptBranch_messy_eq (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (branch : Bool) {A B : F.Carrier desc}
    (hmessy : (if branch then B - z • F.generator desc else B) ≠
      α • (if branch then A - y • F.generator desc else A)) (m : Bool) :
    let crs := pvwCRSOfExponents F desc α y z
    let pk : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
    let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
    (uQ.bind fun s => uQ.bind fun t =>
      PMF.pure (pvwEncryptBranch F desc crs branch pk s.val t.val m)) =
    (uQ.bind fun s => uQ.bind fun t =>
      PMF.pure (pvwEncryptBranch F desc crs branch pk s.val t.val false)) := by
  dsimp only; simp_rw [pvwEncryptBranch_encode, ZMod.natCast_zmod_val]
  let enc : F.Carrier desc × F.Carrier desc → PVWCiphertext :=
    fun p => { c := F.encode desc p.1, d := F.encode desc p.2 }
  have hmap : ∀ bit : Bool,
      ((PMF.uniformOfFintype (ZMod (F.order desc))).bind fun s =>
        (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun t =>
          PMF.pure (enc (s • F.generator desc + t • (α • F.generator desc),
            s • (if branch then A - y • F.generator desc else A) +
            t • (if branch then B - z • F.generator desc else B) +
            pvwEncodeBit F desc bit))) =
      ((PMF.uniformOfFintype (ZMod (F.order desc))).bind fun s =>
        (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun t =>
          PMF.pure (s • F.generator desc + t • (α • F.generator desc),
            s • (if branch then A - y • F.generator desc else A) +
            t • (if branch then B - z • F.generator desc else B) +
            pvwEncodeBit F desc bit)).map enc := fun _ => by simp only [PMF.map_bind, PMF.pure_map]
  rw [hmap m, hmap false, messy_branch_uniform F desc α hmessy (pvwEncodeBit F desc m),
    messy_branch_uniform F desc α hmessy (pvwEncodeBit F desc false)]

/-! ### Record clamping and fair-coin (`sampleExp`) samplers -/

open scoped NNReal

/-- Clamp every component of a `PVWCRS` triple to length at most `B`. -/
@[expose] def pvwClampCRS (B : ℕ) (crs : PVWCRS) : PVWCRS :=
  { h := clampWord B crs.h, u := clampWord B crs.u, v := clampWord B crs.v }

/-- Clamp both components of a `PVWRecvMsg` to length at most `B`. -/
@[expose] def pvwClampRecvMsg (B : ℕ) (pk : PVWRecvMsg) : PVWRecvMsg :=
  { a := clampWord B pk.a, b := clampWord B pk.b }

/-- Clamp both components of a `PVWCiphertext` to length at most `B`. -/
@[expose] def pvwClampCiphertext (B : ℕ) (ct : PVWCiphertext) : PVWCiphertext :=
  { c := clampWord B ct.c, d := clampWord B ct.d }

/-- Clamp all four components of a `PVWSendMsg` to length at most `B`. -/
@[expose] def pvwClampSendMsg (B : ℕ) (sm : PVWSendMsg) : PVWSendMsg :=
  { ct₀ := pvwClampCiphertext B sm.ct₀, ct₁ := pvwClampCiphertext B sm.ct₁ }

/-- Clamping a receiver message is idempotent. -/
theorem pvwClampRecvMsg_idem (B : ℕ) (pk : PVWRecvMsg) :
    pvwClampRecvMsg B (pvwClampRecvMsg B pk) = pvwClampRecvMsg B pk := by
  simp only [pvwClampRecvMsg, PVWRecvMsg.mk.injEq]
  exact ⟨clampWord_of_le (length_clampWord_le B _), clampWord_of_le (length_clampWord_le B _)⟩

/-- Clamping a sender message is idempotent. -/
theorem pvwClampSendMsg_idem (B : ℕ) (sm : PVWSendMsg) :
    pvwClampSendMsg B (pvwClampSendMsg B sm) = pvwClampSendMsg B sm := by
  simp only [pvwClampSendMsg, pvwClampCiphertext, PVWSendMsg.mk.injEq, PVWCiphertext.mk.injEq]
  exact ⟨⟨clampWord_of_le (length_clampWord_le B _), clampWord_of_le (length_clampWord_le B _)⟩,
    ⟨clampWord_of_le (length_clampWord_le B _), clampWord_of_le (length_clampWord_le B _)⟩⟩

/-- Clamping is the identity on every canonical CRS triple `pvwCRSOfExponents`. -/
theorem pvwClampCRS_crsOfExponents (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) :
    pvwClampCRS (F.elemLenBound desc) (pvwCRSOfExponents F desc α y z) =
      pvwCRSOfExponents F desc α y z := by
  simp only [pvwClampCRS, pvwCRSOfExponents,
    clampWord_of_le (F.length_encode_le_elemLenBound desc _)]

/-- Clamping is the identity on any pair of encoded group elements. -/
theorem pvwClampRecvMsg_encode (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (A B : F.Carrier desc) :
    pvwClampRecvMsg (F.elemLenBound desc) { a := F.encode desc A, b := F.encode desc B } =
      { a := F.encode desc A, b := F.encode desc B } := by
  simp only [pvwClampRecvMsg, clampWord_of_le (F.length_encode_le_elemLenBound desc _)]

/-- Clamping is the identity on `pvwChoosePK` under a canonical CRS triple. -/
theorem pvwClampRecvMsg_choosePK (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (b : Bool) (r : ℕ) :
    pvwClampRecvMsg (F.elemLenBound desc)
      (pvwChoosePK F desc (pvwCRSOfExponents F desc α y z) b r) =
      pvwChoosePK F desc (pvwCRSOfExponents F desc α y z) b r := by
  rw [pvwChoosePK_crsOfExponents]
  cases b <;> exact pvwClampRecvMsg_encode F desc _ _

/-- Clamping is the identity on `pvwEncryptPair` under canonical CRS and public key. -/
theorem pvwClampSendMsg_encryptPair (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (A B : F.Carrier desc) (s₀ t₀ s₁ t₁ : ℕ)
    (msgs : OTMessages Bool) :
    let crs := pvwCRSOfExponents F desc α y z
    let pk : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
    pvwClampSendMsg (F.elemLenBound desc) (pvwEncryptPair F desc crs pk s₀ t₀ s₁ t₁ msgs) =
      pvwEncryptPair F desc crs pk s₀ t₀ s₁ t₁ msgs := by
  simp only [pvwClampSendMsg, pvwClampCiphertext, pvwEncryptPair, pvwEncryptBranch_encode,
    clampWord_of_le (F.length_encode_le_elemLenBound desc _)]

/-- Fair-coin (`F.sampleExp`) Decryption-Mode CRS sampler drawing `α, y ← F.sampleExp κ (d κ)`. -/
@[expose] noncomputable def pvwCRS (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    ProbComp PVWCRS := do
  let desc := d κ
  let α ← F.sampleExp κ desc
  let y ← F.sampleExp κ desc
  let wg := F.encode desc (F.generator desc)
  let wh := F.smul (desc, α, wg)
  return { h := wh, u := F.smul (desc, y, wg), v := F.smul (desc, y, wh) }

/-- Switching `pvwCRS` (`F.sampleExp`) to `pvwRealCRS` (`pvwUnifExp`) changes `Game.advantage` by
at most `2 / 2 ^ κ`. -/
theorem advantage_bind_pvwCRS_pvwRealCRS_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (k : PVWCRS → Game) :
    Game.advantage ((pvwCRS F d κ).eval.bind k) ((pvwRealCRS F d κ).eval.bind k) ≤ 2 / 2 ^ κ := by
  have h : (pvwCRS F d κ).eval.bind k =
      (F.sampleExp κ (d κ)).eval.bind fun a => (F.sampleExp κ (d κ)).eval.bind fun b =>
        k (pvwCRSOfExponents F (d κ) (a : ZMod _) (b : ZMod _) ((a : ZMod _) * (b : ZMod _))) := by
    simp only [pvwCRS, pvwCRSOfExponents, F.smul_encode, smul_smul, mul_comm,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rw [h, pvwRealCRS_eval]
  simp only [PMF.bind_bind, PMF.pure_bind]
  exact F.advantage_bind_sampleExp_pair_le κ (d κ)
    fun α β => k (pvwCRSOfExponents F (d κ) α β (α * β))

/-- Every CRS triple in the support of `pvwCRS F d κ` has the canonical exponent form
`pvwCRSOfExponents F (d κ) α y (α * y)`. -/
theorem exists_exponents_of_mem_support_pvwCRS (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {crs : PVWCRS} (hcrs : crs ∈ (pvwCRS F d κ).eval.support) :
    ∃ α y : ZMod (F.order (d κ)), crs = pvwCRSOfExponents F (d κ) α y (α * y) := by
  simp only [pvwCRS, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hcrs
  rcases hcrs with ⟨a, _, b, _, rfl⟩
  refine ⟨(a : ZMod (F.order (d κ))), (b : ZMod (F.order (d κ))), ?_⟩
  simp only [pvwCRSOfExponents, F.smul_encode, smul_smul, mul_comm]

end Cslib.Crypto.Protocols.UC
