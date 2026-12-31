/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.NullifierCollision
public import CslibFrontier.Crypto.Protocols.AnonymousToken.KP800Layout
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleMoleCommon
public import CslibFrontier.Crypto.Protocols.Commitment.IdealPerm.Collision
import CslibFrontier.Crypto.Primitives.ByteString.Uniform

/-!
# Random-Oracle vs. `Keccak-p[800, 12]` Ideal-Permutation Model Composition and Layouts

Formalizes the exact `100`-byte (`800`-bit) `Keccak-p[800, 12]` (`KP800`) input layouts,
pairwise domain separation, bidirectional ideal-permutation security bounds, and round-7 `s7`
meet-in-the-middle circuit equivalences bridging classical random-oracle VOLE-IHAT proofs (Jonathan
Katz's December 2026 MOLE security definitions and proofs draft, with comments from Chris Patton;
cf. [VOLEIHAT2026], [VoleMole2026], and Flamini et al., `eprint.iacr.org/2026/870`) to concrete
`Keccak-p[800, 12]` sponge instantiations (`R_BYTES = 24`, `κ = 192` bits):

1. **`Com(key)` (`voleIhatComState`, `192` variable / `608` fixed bits):**
   * `key : FixedBytes 24` (`κ = 192`), `32`-byte digest (`68`-byte tail `2^{544}`).
   * Valid-state cardinality `|voleIhatComValidSet| = 2^{192}`.
   * Static hiding: `2 * Q * (2^{-192} + 2^{-544})`.
   * Collision binding: `((Q_fwd + 2).choose 2 * 2^{544} + Q_inv * 2^{192}) / (2^{800} - Q)`.
2. **`Tag(c, salt, ctx_iss)` (`voleIhatTagState`, `640` variable / `160` fixed bits):**
   * `c : FixedBytes 32`, `salt : FixedBytes 16`, `ctx_iss : FixedBytes 32` (`80` variable bytes)
     plus a `20`-byte (`160`-bit) fixed zero+DST suffix.
   * Valid-state cardinality `|voleIhatTagValidSet| = 2^{640}`.
   * Fixed-target preimage and collision bounds exhibit the exact inverse-permutation hit term
     `Q_inv * 2^{640} / (2^{800} - Q) ≈ Q_inv / 2^{160}`.
3. **`Derive(key, ctx_red, ctr)` (`voleIhatDeriveState`, `464` variable / `336` fixed bits):**
   * `key : FixedBytes 24`, `ctx_red : FixedBytes 32`, `ctr : FixedBytes 2` (`58` variable bytes)
     plus `42` fixed bytes, truncated to `24`-byte (`192`-bit) nullifiers (`76`-byte tail
     `2^{608}`).
   * Valid-state cardinality `|voleIhatDeriveValidSet| = 2^{464}`.
   * Connects directly to `NullifierCollision`: exact collision probability is
     `2^{-192} + (1 - 2^{-192}) * (2^{608} - 1) / (2^{800} - 1) ≤ 2^{-191}`.
4. **Mutual Domain Separation and Round-7 `s7` Circuit Equivalences:**
   * All three valid sets are pairwise disjoint (`disjoint_voleIhatCom_voleIhatTag`,
     `disjoint_voleIhatCom_voleIhatDerive`, `disjoint_voleIhatTag_voleIhatDerive`).
   * Exact `4 + 3 + 5` meet-in-the-middle round-7 `s7` circuit equivalences (`voleIhatCom_s7_iff`,
     `voleIhatTag_s7_iff`, `voleIhatDerive_s7_iff`) via `keccakP800Perm` and
     `meetResidual_eq_zero_iff`.

Note on scope: this module establishes the exact sponge layouts, domain separation, ideal-perm
bounds, and round-7 circuit equivalences; it does not claim indifferentiability of the combined
`Π_VitH + Keccak-p[800, 12]` proof system.

## Main definitions

* `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatDstCom`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatDstTag`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatDstDerive`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatComState`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.VoleIhatTagInput`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatTagState`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.VoleIhatDeriveInput`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatDeriveState`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatComValidSet`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatTagValidSet`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatDeriveValidSet`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatComPermSpec`.

## Main results

* `Cslib.Crypto.AnonymousToken.VoleIHAT.card_voleIhatComValidSet`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.card_voleIhatTagValidSet`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.card_voleIhatDeriveValidSet`: exact valid-set cardinalities
  (`2^{192}`, `2^{640}`, `2^{464}`).
* `Cslib.Crypto.AnonymousToken.VoleIHAT.disjoint_voleIhatCom_voleIhatTag`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.disjoint_voleIhatCom_voleIhatDerive`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.disjoint_voleIhatTag_voleIhatDerive`: pairwise domain
  separation.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatCom_idealPerm_hiding_le`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatCom_idealPerm_collision_le`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatTag_idealPerm_targetPreimage_le`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatTag_idealPerm_collision_le`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatDerive_nullifierCollision_le_inv_pow_191`:
  bidirectional ideal-permutation security bounds including `Tag`'s `~ Q_inv / 2^{160}` inverse
  hit term.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatCom_s7_iff`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatTag_s7_iff`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatDerive_s7_iff`: round-7 `s7` MitM circuit
  equivalences for `Keccak-p[800, 12]`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleIHAT

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp Cslib.RandomPermutation
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.AnonymousToken.Circuits.Keccak800Mitm
open Cslib.Crypto.Protocols.Commitment.IdealPerm
open scoped NNReal

/-! ### `100`-byte `Keccak-p[800, 12]` layouts for VOLE-IHAT -/

/-- `8`-byte domain-separation suffix tag for `Com` (`"mole\x01c0\x00"`). -/
@[expose] def voleIhatDstCom : List Byte := [0x6d, 0x6f, 0x6c, 0x65, 0x01, 0x63, 0x30, 0x00]

/-- `8`-byte domain-separation suffix tag for `Tag` (`"mole\x01t0\x00"`). -/
@[expose] def voleIhatDstTag : List Byte := [0x6d, 0x6f, 0x6c, 0x65, 0x01, 0x74, 0x30, 0x00]

/-- `8`-byte domain-separation suffix tag for `Derive` (`"mole\x01d0\x00"`). -/
@[expose] def voleIhatDstDerive : List Byte := [0x6d, 0x6f, 0x6c, 0x65, 0x01, 0x64, 0x30, 0x00]

private lemma peel_fixedBytes {n : ℕ} (a b : FixedBytes n) (r₁ r₂ : List Byte)
    (h : a.toList ++ r₁ = b.toList ++ r₂) : a = b ∧ r₁ = r₂ := by
  have hlen : a.toList.length = b.toList.length :=
    (FixedBytes.length_toList a).trans (FixedBytes.length_toList b).symm
  obtain ⟨h1, h2⟩ := List.append_inj h hlen
  exact ⟨List.ofFn_injective h1, h2⟩

/-- `100`-byte `KP800` input state for `Com(key)` with `24`-byte (`192`-bit) key (`R_BYTES = 24`):
`key (24 B) || 0^68 || voleIhatDstCom (8 B)` (`192` variable / `608` fixed bits). -/
@[expose] def voleIhatComState (key : FixedBytes 24) : FixedBytes 100 :=
  FixedBytes.ofListExact (key.toList ++ List.replicate 68 0 ++ voleIhatDstCom)
    (by simp [voleIhatDstCom])

/-- Semantic `640`-bit (`80`-byte) input to `Tag(c, salt, ctx_iss)`. -/
structure VoleIhatTagInput where
  /-- `32`-byte commitment `c`. -/
  c : FixedBytes 32
  /-- `16`-byte issuance salt `salt`. -/
  salt : FixedBytes 16
  /-- `32`-byte issuance context `ctx_iss`. -/
  ctxIss : FixedBytes 32
  deriving DecidableEq, Inhabited

instance : Fintype VoleIhatTagInput :=
  Fintype.ofEquiv (FixedBytes 32 × FixedBytes 16 × FixedBytes 32)
    ⟨fun ⟨c, s, ctx⟩ => ⟨c, s, ctx⟩, fun a => (a.c, a.salt, a.ctxIss), fun _ => rfl, fun _ => rfl⟩

/-- `100`-byte `KP800` input state for `Tag(c, salt, ctx_iss)`:
`c (32 B) || salt (16 B) || ctx_iss (32 B) || 0^12 || voleIhatDstTag (8 B)`, giving `80` variable
bytes (`640` bits) followed by a `20`-byte (`160`-bit) fixed zero+DST suffix. -/
@[expose] def voleIhatTagState (inp : VoleIhatTagInput) : FixedBytes 100 :=
  FixedBytes.ofListExact
    (inp.c.toList ++ inp.salt.toList ++ inp.ctxIss.toList ++ List.replicate 12 0 ++ voleIhatDstTag)
    (by simp [voleIhatDstTag])

/-- Semantic `464`-bit (`58`-byte) input to `Derive(key, ctx_red, ctr)`. -/
structure VoleIhatDeriveInput where
  /-- `24`-byte (`192`-bit) secret key (`R_BYTES = 24`). -/
  key : FixedBytes 24
  /-- `32`-byte redemption context `ctx_red`. -/
  ctxRed : FixedBytes 32
  /-- `2`-byte little-endian counter `ctr ∈ [0, 2^{16} - 1]`. -/
  ctr : FixedBytes 2
  deriving DecidableEq, Inhabited

instance : Fintype VoleIhatDeriveInput :=
  Fintype.ofEquiv (FixedBytes 24 × FixedBytes 32 × FixedBytes 2)
    ⟨fun ⟨k, ctx, ctr⟩ => ⟨k, ctx, ctr⟩, fun a => (a.key, a.ctxRed, a.ctr), fun _ => rfl,
      fun _ => rfl⟩

/-- `100`-byte `KP800` input state for `Derive(key, ctx_red, ctr)`:
`key (24 B) || ctx_red (32 B) || ctr (2 B) || 0^34 || voleIhatDstDerive (8 B)`
(`464` variable / `336` fixed bits). -/
@[expose] def voleIhatDeriveState (inp : VoleIhatDeriveInput) : FixedBytes 100 :=
  FixedBytes.ofListExact
    (inp.key.toList ++ inp.ctxRed.toList ++ inp.ctr.toList ++ List.replicate 34 0 ++
      voleIhatDstDerive)
    (by simp [voleIhatDstDerive])

/-- `voleIhatComState` is injective on `key : FixedBytes 24`. -/
theorem voleIhatComState_injective : Function.Injective voleIhatComState := by
  intro k₁ k₂ h
  have hlist := congrArg FixedBytes.toList h
  simp only [voleIhatComState, FixedBytes.toList_ofListExact, List.append_assoc] at hlist
  exact (peel_fixedBytes k₁ k₂ _ _ hlist).1

/-- `voleIhatTagState` is injective on `(c, salt, ctx_iss)`. -/
theorem voleIhatTagState_injective : Function.Injective voleIhatTagState := by
  rintro ⟨c₁, s₁, x₁⟩ ⟨c₂, s₂, x₂⟩ h
  have hlist := congrArg FixedBytes.toList h
  simp only [voleIhatTagState, FixedBytes.toList_ofListExact, List.append_assoc] at hlist
  obtain ⟨rfl, hlist₁⟩ := peel_fixedBytes c₁ c₂ _ _ hlist
  obtain ⟨rfl, hlist₂⟩ := peel_fixedBytes s₁ s₂ _ _ hlist₁
  obtain ⟨rfl, _⟩ := peel_fixedBytes x₁ x₂ _ _ hlist₂
  rfl

/-- `voleIhatDeriveState` is injective on `(key, ctx_red, ctr)`. -/
theorem voleIhatDeriveState_injective : Function.Injective voleIhatDeriveState := by
  rintro ⟨k₁, c₁, n₁⟩ ⟨k₂, c₂, n₂⟩ h
  have hlist := congrArg FixedBytes.toList h
  simp only [voleIhatDeriveState, FixedBytes.toList_ofListExact, List.append_assoc] at hlist
  obtain ⟨rfl, hlist₁⟩ := peel_fixedBytes k₁ k₂ _ _ hlist
  obtain ⟨rfl, hlist₂⟩ := peel_fixedBytes c₁ c₂ _ _ hlist₁
  obtain ⟨rfl, _⟩ := peel_fixedBytes n₁ n₂ _ _ hlist₂
  rfl

/-- Valid `100`-byte `Com` input states (`|voleIhatComValidSet| = 2^{192}`). -/
noncomputable def voleIhatComValidSet : Finset (FixedBytes 100) :=
  Finset.univ.image voleIhatComState

/-- Valid `100`-byte `Tag` input states (`|voleIhatTagValidSet| = 2^{640}`). -/
noncomputable def voleIhatTagValidSet : Finset (FixedBytes 100) :=
  Finset.univ.image voleIhatTagState

/-- Valid `100`-byte `Derive` input states (`|voleIhatDeriveValidSet| = 2^{464}`). -/
noncomputable def voleIhatDeriveValidSet : Finset (FixedBytes 100) :=
  Finset.univ.image voleIhatDeriveState

/-- Membership characterization for `voleIhatComValidSet`. -/
@[simp] theorem mem_voleIhatComValidSet {s : FixedBytes 100} :
    s ∈ voleIhatComValidSet ↔ ∃ key, voleIhatComState key = s := by
  simp [voleIhatComValidSet]

/-- Membership characterization for `voleIhatTagValidSet`. -/
@[simp] theorem mem_voleIhatTagValidSet {s : FixedBytes 100} :
    s ∈ voleIhatTagValidSet ↔ ∃ inp, voleIhatTagState inp = s := by
  simp [voleIhatTagValidSet]

/-- Membership characterization for `voleIhatDeriveValidSet`. -/
@[simp] theorem mem_voleIhatDeriveValidSet {s : FixedBytes 100} :
    s ∈ voleIhatDeriveValidSet ↔ ∃ inp, voleIhatDeriveState inp = s := by
  simp [voleIhatDeriveValidSet]

/-- Exact cardinality `2^{192}` of `voleIhatComValidSet`. -/
theorem card_voleIhatComValidSet : voleIhatComValidSet.card = 2 ^ 192 := by
  rw [voleIhatComValidSet, Finset.card_image_of_injective _ voleIhatComState_injective,
    Finset.card_univ, FixedBytes.card]

/-- Exact cardinality `2^{640}` of `voleIhatTagValidSet` (`20` fixed zero+DST suffix bytes). -/
theorem card_voleIhatTagValidSet : voleIhatTagValidSet.card = 2 ^ 640 := by
  rw [voleIhatTagValidSet, Finset.card_image_of_injective _ voleIhatTagState_injective,
    Finset.card_univ, Fintype.ofEquiv_card]
  simp only [Fintype.card_prod, FixedBytes.card, ← pow_add]

/-- Exact cardinality `2^{464}` of `voleIhatDeriveValidSet`. -/
theorem card_voleIhatDeriveValidSet : voleIhatDeriveValidSet.card = 2 ^ 464 := by
  rw [voleIhatDeriveValidSet, Finset.card_image_of_injective _ voleIhatDeriveState_injective,
    Finset.card_univ, Fintype.ofEquiv_card]
  simp only [Fintype.card_prod, FixedBytes.card, ← pow_add]

/-! ### Pairwise domain separation at byte index `97` (`'c'` vs `'t'` vs `'d'`) -/

private lemma byte97_of_suffix {pre dst : List Byte} (hpre : pre.length = 92)
    (hlen : (pre ++ dst).length = 100) :
    FixedBytes.ofListExact (pre ++ dst) hlen ⟨97, by decide⟩ = dst[5]'(by
      have hlen' := hlen
      rw [List.length_append, hpre] at hlen'
      omega) := by
  have hlist : (FixedBytes.ofListExact (pre ++ dst) hlen).toList = pre ++ dst :=
    FixedBytes.toList_ofListExact _ _
  have h97 := congrArg (fun l : List Byte => l[97]?) hlist
  have hlt1 : 97 < (FixedBytes.ofListExact (pre ++ dst) hlen).toList.length := by
    rw [FixedBytes.length_toList]
    omega
  have hlt2 : 97 < (pre ++ dst).length := by omega
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at h97
  have hval := Option.some.inj h97
  simp only [FixedBytes.toList, List.getElem_ofFn] at hval
  rw [hval, List.getElem_append_right (by omega)]
  simp only [hpre]

private lemma voleIhatComState_byte97 (key : FixedBytes 24) :
    voleIhatComState key ⟨97, by decide⟩ = (0x63 : Byte) :=
  byte97_of_suffix (pre := key.toList ++ List.replicate 68 0) (dst := voleIhatDstCom)
    (by simp) _

private lemma voleIhatTagState_byte97 (inp : VoleIhatTagInput) :
    voleIhatTagState inp ⟨97, by decide⟩ = (0x74 : Byte) :=
  byte97_of_suffix (pre := inp.c.toList ++ inp.salt.toList ++ inp.ctxIss.toList ++
      List.replicate 12 0) (dst := voleIhatDstTag) (by simp) _

private lemma voleIhatDeriveState_byte97 (inp : VoleIhatDeriveInput) :
    voleIhatDeriveState inp ⟨97, by decide⟩ = (0x64 : Byte) :=
  byte97_of_suffix (pre := inp.key.toList ++ inp.ctxRed.toList ++ inp.ctr.toList ++
      List.replicate 34 0) (dst := voleIhatDstDerive) (by simp) _

/-- `voleIhatComValidSet` and `voleIhatTagValidSet` are disjoint (byte `97`: `'c' ≠ 't'`). -/
theorem disjoint_voleIhatCom_voleIhatTag : Disjoint voleIhatComValidSet voleIhatTagValidSet := by
  refine Finset.disjoint_left.mpr fun s hs ht => ?_
  rw [mem_voleIhatComValidSet] at hs
  rw [mem_voleIhatTagValidSet] at ht
  rcases hs with ⟨k, hk⟩
  rcases ht with ⟨inp, hinp⟩
  have heq : voleIhatComState k = voleIhatTagState inp := hk.trans hinp.symm
  have h := (voleIhatComState_byte97 k).symm.trans
    ((congrFun heq ⟨97, by decide⟩).trans (voleIhatTagState_byte97 inp))
  exact absurd h (by decide)

/-- `voleIhatComValidSet` and `voleIhatDeriveValidSet` are disjoint (byte `97`: `'c' ≠ 'd'`). -/
theorem disjoint_voleIhatCom_voleIhatDerive :
    Disjoint voleIhatComValidSet voleIhatDeriveValidSet := by
  refine Finset.disjoint_left.mpr fun s hs ht => ?_
  rw [mem_voleIhatComValidSet] at hs
  rw [mem_voleIhatDeriveValidSet] at ht
  rcases hs with ⟨k, hk⟩
  rcases ht with ⟨inp, hinp⟩
  have heq : voleIhatComState k = voleIhatDeriveState inp := hk.trans hinp.symm
  have h := (voleIhatComState_byte97 k).symm.trans
    ((congrFun heq ⟨97, by decide⟩).trans (voleIhatDeriveState_byte97 inp))
  exact absurd h (by decide)

/-- `voleIhatTagValidSet` and `voleIhatDeriveValidSet` are disjoint (byte `97`: `'t' ≠ 'd'`). -/
theorem disjoint_voleIhatTag_voleIhatDerive :
    Disjoint voleIhatTagValidSet voleIhatDeriveValidSet := by
  refine Finset.disjoint_left.mpr fun s hs ht => ?_
  rw [mem_voleIhatTagValidSet] at hs
  rw [mem_voleIhatDeriveValidSet] at ht
  rcases hs with ⟨t, ht'⟩
  rcases ht with ⟨d, hd⟩
  have heq : voleIhatTagState t = voleIhatDeriveState d := ht'.trans hd.symm
  have h := (voleIhatTagState_byte97 t).symm.trans
    ((congrFun heq ⟨97, by decide⟩).trans (voleIhatDeriveState_byte97 d))
  exact absurd h (by decide)

/-! ### Bidirectional ideal-permutation security bounds (including `Tag`'s `~ Q_inv / 2^{160}`) -/

/-- `PermCommitmentSpec` for VOLE-IHAT `Com(key)` (`key : FixedBytes 24`, `32`-byte digest,
`68`-byte discarded tail). -/
@[expose] def voleIhatComPermSpec :
    PermCommitmentSpec Unit (FixedBytes 24) (FixedBytes 32) (FixedBytes 68) (FixedBytes 100) where
  stateEquiv := kp800StateSplitEquiv
  encode _ key := voleIhatComState key
  encode_inj _ _ _ h := voleIhatComState_injective h

/-- Bidirectional ideal-permutation static hiding bound for `Com(key)` (`κ = 192`):
advantage at most `2 * Q * (2^{-192} + 2^{-544})`. -/
theorem voleIhatCom_idealPerm_hiding_le
    (A : FixedBytes 32 → ProbOracleComp (PermOracleSpec (FixedBytes 100)) Bool)
    {Q : ℕ} (hQ : ∀ c, ProbOracleComp.IsQueryBounded (A c) Q) :
    Game.advantage (permComHidingWorld voleIhatComPermSpec () A)
        (permComHidingWorld voleIhatComPermSpec () A) ≤
      2 * (Q : ℝ≥0) * (((2 ^ 192 : ℕ) : ℝ≥0)⁻¹ + ((2 ^ 544 : ℕ) : ℝ≥0)⁻¹) := by
  have h := permComHiding_advantage_le voleIhatComPermSpec () () A hQ
  have h24 : Fintype.card (FixedBytes 24) = 2 ^ 192 := by
    rw [FixedBytes.card, show 8 * 24 = 192 by decide]
  have h68 : Fintype.card (FixedBytes 68) = 2 ^ 544 := by
    rw [FixedBytes.card, show 8 * 68 = 544 by decide]
  rwa [h24, h68] at h

/-- Bidirectional ideal-permutation collision-binding bound for `Com(key)` (`κ = 192`):
`((Q_fwd + 2).choose 2 * 2^{544} + Q_inv * 2^{192}) / (2^{800} - (Q_fwd + Q_inv + 2))`
whenever `Q_fwd + Q_inv + 2 < 2^{800}`. -/
theorem voleIhatCom_idealPerm_collision_le
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100 × FixedBytes 100))
    {Q_fwd Q_inv : ℕ} (hQ : Q_fwd + Q_inv + 2 < 2 ^ 800)
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv) :
    Game.succProbability (permCollisionGame kp800StateSplitEquiv voleIhatComValidSet A) ≤
      (((Q_fwd + 2).choose 2 * 2 ^ 544 + Q_inv * 2 ^ 192 : ℕ) : ℝ≥0) *
        ((2 ^ 800 - (Q_fwd + Q_inv + 2) : ℕ) : ℝ≥0)⁻¹ := by
  have h := permCollision_succProbability_le kp800StateSplitEquiv voleIhatComValidSet A hFwd hInv
  have h68 : Fintype.card (FixedBytes 68) = 2 ^ 544 := by
    rw [FixedBytes.card, show 8 * 68 = 544 by decide]
  have h100 : Fintype.card (FixedBytes 100) = 2 ^ 800 := by
    rw [FixedBytes.card, show 8 * 100 = 800 by decide]
  have hden : ((2 ^ 800 - (Q_fwd + Q_inv + 2) : ℕ) : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hQ).ne'
  rw [← ENNReal.coe_le_coe, ENNReal.coe_mul, ENNReal.coe_inv hden, ENNReal.coe_natCast,
    ENNReal.coe_natCast]
  rwa [h68, h100, card_voleIhatComValidSet] at h

/-- **`Tag` ideal-permutation fixed-target preimage bound (exhibiting `~ Q_inv / 2^{160}` for
`Tag`'s `20`-byte fixed zero+DST suffix)**: for any `m`-byte UOV target truncation (`m ≤ 100`,
e.g., `m = 45` for `uovTargetOutputEquiv`), an adversary making `(Q_fwd, Q_inv)` queries
(`Q_fwd + Q_inv + 1 < 2^{800}`) finds a valid `Tag` input hitting a fixed target with probability
at most `((Q_fwd + 1) * 2^{8*(100-m)} + Q_inv * 2^{640}) / (2^{800} - (Q_fwd + Q_inv + 1))`.
Notice `2^{640} / 2^{800} = 2^{-160}`, giving the exact `~ Q_inv / 2^{160}` inverse-query term. -/
theorem voleIhatTag_idealPerm_targetPreimage_le {m : ℕ} (hm : m ≤ 100) (tStar : FixedBytes m)
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100))
    {Q_fwd Q_inv : ℕ} (hQ : Q_fwd + Q_inv + 1 < 2 ^ 800)
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv) :
    Game.succProbability (permComTargetPreimageGame (kp800PrefixEquiv m hm) voleIhatTagValidSet
        tStar A) ≤
      (((Q_fwd + 1 : ℕ) : ℝ≥0) * ((2 ^ (8 * (100 - m)) : ℕ) : ℝ≥0) +
        (Q_inv : ℝ≥0) * ((2 ^ 640 : ℕ) : ℝ≥0)) *
        ((2 ^ 800 - (Q_fwd + Q_inv + 1) : ℕ) : ℝ≥0)⁻¹ := by
  have h := permComTargetPreimage_succProbability_le (kp800PrefixEquiv m hm) voleIhatTagValidSet
    tStar A hFwd hInv
  have h100 : Fintype.card (FixedBytes 100) = 2 ^ 800 := by
    rw [FixedBytes.card, show 8 * 100 = 800 by decide]
  have hden : ((2 ^ 800 - (Q_fwd + Q_inv + 1) : ℕ) : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hQ).ne'
  rw [← ENNReal.coe_le_coe, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul,
    ENNReal.coe_inv hden, ENNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.coe_natCast,
    ENNReal.coe_natCast, ENNReal.coe_natCast]
  rwa [FixedBytes.card (100 - m), h100, card_voleIhatTagValidSet] at h

/-- **`Tag` ideal-permutation collision bound (exhibiting `~ Q_inv / 2^{160}`):**
for `45`-byte UOV targets (`uovTargetOutputEquiv`, `55`-byte tail `2^{440}`) and
`Q_fwd + Q_inv + 2 < 2^{800}`, collision probability is at most
`((Q_fwd + 2).choose 2 * 2^{440} + Q_inv * 2^{640}) / (2^{800} - (Q_fwd + Q_inv + 2))`. -/
theorem voleIhatTag_idealPerm_collision_le
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100 × FixedBytes 100))
    {Q_fwd Q_inv : ℕ} (hQ : Q_fwd + Q_inv + 2 < 2 ^ 800)
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv) :
    Game.succProbability (permCollisionGame uovTargetOutputEquiv voleIhatTagValidSet A) ≤
      (((Q_fwd + 2).choose 2 * 2 ^ 440 + Q_inv * 2 ^ 640 : ℕ) : ℝ≥0) *
        ((2 ^ 800 - (Q_fwd + Q_inv + 2) : ℕ) : ℝ≥0)⁻¹ := by
  have h := permCollision_succProbability_le uovTargetOutputEquiv voleIhatTagValidSet A hFwd hInv
  have h55 : Fintype.card (FixedBytes 55) = 2 ^ 440 := by
    rw [FixedBytes.card, show 8 * 55 = 440 by decide]
  have h100 : Fintype.card (FixedBytes 100) = 2 ^ 800 := by
    rw [FixedBytes.card, show 8 * 100 = 800 by decide]
  have hden : ((2 ^ 800 - (Q_fwd + Q_inv + 2) : ℕ) : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hQ).ne'
  rw [← ENNReal.coe_le_coe, ENNReal.coe_mul, ENNReal.coe_inv hden, ENNReal.coe_natCast,
    ENNReal.coe_natCast]
  rwa [h55, h100, card_voleIhatTagValidSet] at h

private lemma two_le_two_pow_of_pos {n : ℕ} (hn : 1 ≤ n) : 2 ≤ 2 ^ n := by
  have h := Nat.pow_le_pow_right (n := 2) (by decide) hn
  rwa [pow_one] at h

/-- Connection between `voleIhatDeriveState` (`R_BYTES = 24`, `κ = 192`) and the exact
ideal-permutation nullifier-collision theorem: for every fixed `(ctxRed, ctr)`, the collision
probability is `voleIhatNullifierCollisionProb 192 ≤ 2^{-191}`. -/
theorem voleIhatDerive_nullifierCollision_le_inv_pow_191
    (ctxRed : FixedBytes 32) (ctr : FixedBytes 2) :
    (Game.succProbability (idealPermNullifierCollisionGame ihatDeriveOutputEquiv
        (fun key : FixedBytes 24 => voleIhatDeriveState ⟨key, ctxRed, ctr⟩)) : ℝ) ≤
      ((2 : ℝ) ^ 191)⁻¹ := by
  have hinj : Function.Injective
      (fun key : FixedBytes 24 => voleIhatDeriveState ⟨key, ctxRed, ctr⟩) :=
    fun _ _ h => congrArg VoleIhatDeriveInput.key (voleIhatDeriveState_injective h)
  have h100 : Fintype.card (FixedBytes 100) = 2 ^ 800 := by
    rw [FixedBytes.card, show 8 * 100 = 800 by decide]
  have h2 : 2 ≤ Fintype.card (FixedBytes 100) := by
    rw [h100]
    exact two_le_two_pow_of_pos (show 1 ≤ 800 by decide)
  rw [idealPermNullifierCollision_eq ihatDeriveOutputEquiv _ hinj h2]
  have h24 : Fintype.card (FixedBytes 24) = 2 ^ 192 := by
    rw [FixedBytes.card, show 8 * 24 = 192 by decide]
  have h76 : Fintype.card (FixedBytes 76) = 2 ^ 608 := by
    rw [FixedBytes.card, show 8 * 76 = 608 by decide]
  rw [h24, h76, h100]
  exact voleIhatNullifierCollision_le_of_ge_192 le_rfl

/-! ### Round-7 `s7` meet-in-the-middle circuit equivalences (`300` extra witness bytes) -/

/-- Exact round-7 `s7` meet-in-the-middle equivalence for `Com(key)` under `keccakP800Perm rc`
(`100` B witness `s7Com`). -/
theorem voleIhatCom_s7_iff (rc : Fin 12 → Fin 32 → Bool) (key : FixedBytes 24)
    (c : FixedBytes 32) :
    (∃ s7Com : KState (ZMod 2),
      meetResidual rc (fixedBytes100ToKState (voleIhatComState key)) s7Com = 0 ∧
      (kp800StateSplitEquiv (kStateToFixedBytes100 (forward5 rc s7Com))).1 = c) ↔
    (kp800StateSplitEquiv (keccakP800Perm rc (voleIhatComState key))).1 = c := by
  rw [keccakP800Perm_apply]
  constructor
  · rintro ⟨s7, hmeet, hout⟩
    rw [meetResidual_eq_zero_iff] at hmeet
    simpa [hmeet] using hout
  · intro h
    exact ⟨middle3 rc (forward4 rc (fixedBytes100ToKState (voleIhatComState key))),
      (meetResidual_eq_zero_iff _ _ _).mpr rfl, h⟩

/-- Exact round-7 `s7` meet-in-the-middle equivalence for `Tag(c, salt, ctx_iss)` under
`keccakP800Perm rc` (`100` B witness `s7Tag`). -/
theorem voleIhatTag_s7_iff (rc : Fin 12 → Fin 32 → Bool) (inp : VoleIhatTagInput)
    (t : FixedBytes 45) :
    (∃ s7Tag : KState (ZMod 2),
      meetResidual rc (fixedBytes100ToKState (voleIhatTagState inp)) s7Tag = 0 ∧
      (uovTargetOutputEquiv (kStateToFixedBytes100 (forward5 rc s7Tag))).1 = t) ↔
    (uovTargetOutputEquiv (keccakP800Perm rc (voleIhatTagState inp))).1 = t := by
  rw [keccakP800Perm_apply]
  constructor
  · rintro ⟨s7, hmeet, hout⟩
    rw [meetResidual_eq_zero_iff] at hmeet
    simpa [hmeet] using hout
  · intro h
    exact ⟨middle3 rc (forward4 rc (fixedBytes100ToKState (voleIhatTagState inp))),
      (meetResidual_eq_zero_iff _ _ _).mpr rfl, h⟩

/-- Exact round-7 `s7` meet-in-the-middle equivalence for `Derive(key, ctx_red, ctr)` under
`keccakP800Perm rc` (`100` B witness `s7Derive`). Together with `s7Com` and `s7Tag`, the three
round-7 midpoints account for the `300` extra witness bytes of `vole-mole-rs`'s `KP800` circuit. -/
theorem voleIhatDerive_s7_iff (rc : Fin 12 → Fin 32 → Bool) (inp : VoleIhatDeriveInput)
    (nf : FixedBytes 24) :
    (∃ s7Derive : KState (ZMod 2),
      meetResidual rc (fixedBytes100ToKState (voleIhatDeriveState inp)) s7Derive = 0 ∧
      (ihatDeriveOutputEquiv (kStateToFixedBytes100 (forward5 rc s7Derive))).1 = nf) ↔
    (ihatDeriveOutputEquiv (keccakP800Perm rc (voleIhatDeriveState inp))).1 = nf := by
  rw [keccakP800Perm_apply]
  constructor
  · rintro ⟨s7, hmeet, hout⟩
    rw [meetResidual_eq_zero_iff] at hmeet
    simpa [hmeet] using hout
  · intro h
    exact ⟨middle3 rc (forward4 rc (fixedBytes100ToKState (voleIhatDeriveState inp))),
      (meetResidual_eq_zero_iff _ _ _).mpr rfl, h⟩

end Cslib.Crypto.AnonymousToken.VoleIHAT
