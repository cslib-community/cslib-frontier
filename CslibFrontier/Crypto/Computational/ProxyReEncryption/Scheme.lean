/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProxyReEncryption
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyCPA
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level Proxy Re-Encryption Schemes (`BBS` and `AFGH`)

This module lifts the algebraic identities of
`CslibFrontier/Crypto/Computational/ProxyReEncryption.lean` to uniform strict-PPT (`IsPPTOn` /
`ComputableInPolyTime`) word-level algorithms with deterministic support-level correctness:

1. **Bidirectional Blaze–Bleumer–Strauss (`Cslib.Crypto.ProxyReEncryption.BBS`)** over a
   `PrimeOrderGroupFamily` `F`: `bbsKeyGen`, `bbsReKeyGen`, `bbsEncryptEncoded`, `bbsReEncrypt`,
   `bbsDecryptEncoded`, bit-level `bbsEncryptBit`/`bbsDecryptBit`, bitwise word operations
   `bbsWordEncrypt`/`bbsWordReEncrypt`/`bbsWordDecrypt`, and PRE key-bundle generator
   `bbsPreKeyGen`.
2. **Unidirectional Ateniese–Fu–Green–Hohenberger (`Cslib.Crypto.ProxyReEncryption.AFGH`)** over a
   symmetric `PairingGroupFamily` `P` (`P.G₁ = P.G₀.self`): `afghKeyGen`, `afghReKeyGen`,
   `afghTargetPk`, level-1 operations (`afghEncrypt₁Encoded`, `afghDecrypt₁Encoded`), level-2
   operations (`afghEncrypt₂Encoded`, `afghDecrypt₂Encoded`, `afghDecrypt₂WeakEncoded`), cross-level
   re-encryption (`afghReEncrypt`, `afghColludeWeakKey`), bit/word interfaces, and PRE key-bundle
   generators (`afghLevel1PreKeyGen`, `afghLevel2PreKeyGen`).

## References

* M. Blaze, G. Bleumer, and M. Strauss, "Divertible Protocols and Atomic Proxy Cryptography",
  EUROCRYPT 1998.
* G. Ateniese, K. Fu, M. Green, and S. Hohenberger, "Improved Proxy Re-Encryption Schemes with
  Applications to Secure Distributed Storage", NDSS 2005.
-/

public section

namespace Cslib.Crypto.ProxyReEncryption

open Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Shared nonzero exponent sampling, group arithmetic, and symmetric pairing helpers -/

section SharedHelpers

/-- Uniform-approximate sampling of a nonzero exponent in `{1, …, F.order d - 1}`: sample
`a ← F.sampleExp n d` and map `0 mod q` to `1`. -/
noncomputable def sampleNonzeroExp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp ℕ := do
  let a ← F.sampleExp n d
  return if a % F.order d = 0 then 1 else a % F.order d

/-- `sampleNonzeroExp` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_sampleNonzeroExp {F : PrimeOrderGroupFamily} {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc} (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc) :
    IsPPTOn enc encNat fun x => sampleNonzeroExp F (n x) (d x) := by
  unfold sampleNonzeroExp
  have hmod : ComputableInPolyTime (fun p : α × ℕ => p.2 % F.order (d p.1))
      (encProd enc encNat) encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd enc encNat)
      (F.computableInPolyTime_order.comp (hd.comp (ComputableInPolyTime.fst enc encNat)))
  have hret : ComputableInPolyTime
      (fun p : α × ℕ => if p.2 % F.order (d p.1) = 0 then 1 else p.2 % F.order (d p.1))
      (encProd enc encNat) encNat :=
    (ComputableInPolyTime.decide_eq' hmod (.const 0)).ite_decide (.const 1) hmod
  exact (F.isPPTOn_sampleExp hn hd).bind_with hret.isPPTOn

/-- Every output `a` in the support of `sampleNonzeroExp F n d` satisfies `0 < a < F.order d`. -/
theorem sampleNonzeroExp_pos_lt (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {a : ℕ}
    (ha : a ∈ (ProbComp.eval (sampleNonzeroExp F n d)).support) :
    0 < a ∧ a < F.order d := by
  supp_cases ha [sampleNonzeroExp] with ⟨a₀, _, rfl⟩
  have hq : 2 ≤ F.order d := (F.prime_order d).two_le
  split_ifs with h0
  · exact ⟨zero_lt_one, by omega⟩
  · exact ⟨Nat.pos_of_ne_zero h0, Nat.mod_lt a₀ (by omega)⟩

/-- Any natural `a` with `0 < a < q` is nonzero in `ZMod q`. -/
theorem natCast_ne_zero_of_pos_lt {q a : ℕ} (ha : 0 < a) (hlt : a < q) :
    (a : ZMod q) ≠ 0 := by
  have : NeZero q := ⟨by omega⟩
  intro hzero
  have hval := congrArg ZMod.val hzero
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
  omega

/-- Every output of `sampleNonzeroExp F n d` is nonzero modulo `F.order d`. -/
theorem sampleNonzeroExp_ne_zero (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {a : ℕ}
    (ha : a ∈ (ProbComp.eval (sampleNonzeroExp F n d)).support) :
    (a : ZMod (F.order d)) ≠ 0 := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  obtain ⟨hpos, hlt⟩ := sampleNonzeroExp_pos_lt F n d ha
  exact natCast_ne_zero_of_pos_lt hpos hlt

/-- When `0 < a < q` and `q` is prime, `BinaryGcd.modInv a q` casts to `(a : ZMod q)⁻¹`. -/
theorem natCast_modInv_eq_inv {q a : ℕ} (hq : q.Prime) (ha : 0 < a) (hlt : a < q) :
    ((BinaryGcd.modInv a q : ℕ) : ZMod q) = (a : ZMod q)⁻¹ := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hcop : Nat.Coprime a q := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hlt)).symm
  rw [BinaryGcd.modInv_eq_zmod_inv_val hq.pos hcop, ZMod.natCast_zmod_val]

/-- Two `Game` mixtures over `PMF.uniformOfFintype α` that agree away from one point `a₀` differ
by at most `(Fintype.card α : ℝ≥0)⁻¹`. -/
theorem advantage_bind_uniformOfFintype_congr_ne_le {α : Type*} [Fintype α] [Nonempty α]
    (a₀ : α) (g₁ g₂ : α → Game) (hne : ∀ a, a ≠ a₀ → g₁ a = g₂ a) :
    Game.advantage ((PMF.uniformOfFintype α).bind g₁) ((PMF.uniformOfFintype α).bind g₂) ≤
      (Fintype.card α : ℝ≥0)⁻¹ := by
  classical
  let err : α → Game := fun a => PMF.pure (decide (a = a₀))
  have herr : Game.succProbability ((PMF.uniformOfFintype α).bind err) =
      (Fintype.card α : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, PMF.bind_apply, tsum_fintype]
    simp [err, PMF.uniformOfFintype_apply, PMF.pure_apply, eq_comm (a := true),
      ENNReal.toNNReal_inv]
  refine (Game.advantage_bind_le_succProbability_bind (PMF.uniformOfFintype α) g₁ g₂ err
    fun a => ?_).trans herr.le
  by_cases ha : a = a₀
  · simp only [err, ha, decide_true, PMF.pure_apply, ↓reduceIte]
    exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
  · simp [hne a ha]

/-- Replacing `sampleNonzeroExp F n d` by uniform `ZMod (F.order d)` changes `Game.advantage` by at
most `(F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n`. -/
theorem advantage_bind_sampleNonzeroExp_le (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (sampleNonzeroExp F n d)).bind fun a => k (a : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind k) ≤
      (F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let f : ZMod (F.order d) → Game := fun x => k (if x = 0 then 1 else x)
  have hsamp :
      (ProbComp.eval (sampleNonzeroExp F n d)).bind (fun a => k (a : ZMod (F.order d))) =
        (ProbComp.eval (F.sampleExp n d)).bind fun a => f (a : ZMod (F.order d)) := by
    simp only [sampleNonzeroExp, pmf_norm, f]
    refine PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    have h0 : (a % F.order d = 0) ↔ ((a : ZMod (F.order d)) = 0) := by
      rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    split_ifs with h1 h2 h2
    · simp only [Nat.cast_one]
    · exact absurd (h0.mp h1) h2
    · exact absurd (h0.mpr h2) h1
    · simp only [ZMod.natCast_mod]
  rw [hsamp, add_comm]
  refine (Game.advantage_triangle _
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind f) _).trans (add_le_add ?_ ?_)
  · exact F.advantage_bind_sampleExp_le n d f
  · simpa only [ZMod.card] using
      advantage_bind_uniformOfFintype_congr_ne_le (0 : ZMod (F.order d)) f k
        fun a ha => by simp [f, ha]

/-- Word-level subtraction `y - x` in `F.Carrier d` computed as `y + (order d - 1) • x`. -/
@[expose] def groupSub (F : PrimeOrderGroupFamily) (d : F.Desc) (y x : List Bool) : List Bool :=
  F.add (d, y, F.smul (d, F.order d - 1, x))

/-- On canonical encodings, `groupSub F d` computes `F.encode d (y - x)`. -/
@[simp] theorem groupSub_encode (F : PrimeOrderGroupFamily) (d : F.Desc) (y x : F.Carrier d) :
    groupSub F d (F.encode d y) (F.encode d x) = F.encode d (y - x) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simp only [groupSub, F.smul_encode, ZMod.natCast_self_sub_one, neg_smul, one_smul,
    F.add_encode, sub_eq_add_neg]

/-- `groupSub` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_groupSub {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {y x : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hy : ComputableInPolyTime y enc encBits)
    (hx : ComputableInPolyTime x enc encBits) :
    ComputableInPolyTime (fun a => groupSub F (d a) (y a) (x a)) enc encBits := by
  unfold groupSub
  have hord := ComputableInPolyTime.binary_sub' (F.computableInPolyTime_order.comp hd) (.const 1)
  have hsmul := F.computableInPolyTime_smul.comp (hd.prod (hord.prod hx))
  exact F.computableInPolyTime_add.comp (hd.prod (hy.prod hsmul))

/-- Map a single-bit re-encryption function across every framed ciphertext bit component. -/
@[expose] def bitwiseReEncrypt (reEnc : List Bool → List Bool → List Bool)
    (rk ct : List Bool) : List Bool :=
  encList encBits ((frames ct).map (reEnc rk))

/-- `bitwiseReEncrypt reEnc` is computable in polynomial time whenever `reEnc` is. -/
theorem computableInPolyTime_bitwiseReEncrypt {reEnc : List Bool → List Bool → List Bool}
    (hre : ComputableInPolyTime (fun p : List Bool × List Bool => reEnc p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun p : List Bool × List Bool => bitwiseReEncrypt reEnc p.1 p.2)
      (encProd encBits encBits) encBits := by
  unfold bitwiseReEncrypt
  have hframes : ComputableInPolyTime (fun p : List Bool × List Bool => frames p.2)
      (encProd encBits encBits) (encList encBits) :=
    computableInPolyTime_frames.comp (ComputableInPolyTime.snd encBits encBits)
  have hstep : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => reEnc q.1.1 q.2)
      (encProd (encProd encBits encBits) encBits) encBits :=
    hre.comp ((ComputableInPolyTime.fst _ _).fst'.prod (ComputableInPolyTime.snd _ _))
  exact (ComputableInPolyTime.mapWithInput hframes hstep).encoding_comp

/-- `bitwiseReEncrypt reEnc rk` on a framed list maps `reEnc rk` across the list. -/
@[simp] theorem bitwiseReEncrypt_encList (reEnc : List Bool → List Bool → List Bool)
    (rk : List Bool) (cts : List (List Bool)) :
    bitwiseReEncrypt reEnc rk (encList encBits cts) = encList encBits (cts.map (reEnc rk)) := by
  simp only [bitwiseReEncrypt, frames_encList, List.map_map, Function.comp_def, encBits_apply]

/-- Nested `encProd` word encoding of three bit strings (used for PRE two-party key bundles). -/
abbrev encPreTriple : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Nested `encProd` word encoding of four bit strings (used for `AFGH` level-1 PRE bundles). -/
abbrev encPreQuad : (List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits encPreTriple

private theorem undelimit_encProd_bits {α β : Type} (encA : α ↪ List Bool)
    (encB : β ↪ List Bool) (a : α) (b : β) :
    undelimit (encProd encA encB (a, b)) = encA a := by
  simp only [encProd_apply, undelimit_delimit_append]

private theorem dropDelimited_encProd_bits {α : Type} (encA : α ↪ List Bool) (a : α)
    (b : List Bool) :
    dropDelimited (encProd encA encBits (a, b)) = b := by
  simp only [encProd_apply, encBits_apply, dropDelimited_delimit_append]

/-- Parameterized `ComputableInPolyTime` helper for keyed bitwise mapping (`reEnc` or `decBit`). -/
private theorem computableInPolyTime_keyedBitwiseMap {β : Type} {encB : β ↪ List Bool}
    {stepFn : ℕ → List Bool → List Bool → β}
    (hstepFn : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => stepFn x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encB) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => (frames x.2.2).map (stepFn x.1 x.2.1))
      (encKeyedInput encBits) (encList encB) := by
  let E := encKeyedInput encBits
  have hrest := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  have hframes := computableInPolyTime_frames.comp hrest.snd'
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × List Bool => stepFn q.1.1 q.1.2.1 q.2)
      (encProd E encBits) encB := by
    have hin := ComputableInPolyTime.fst E encBits
    exact hstepFn.comp (hin.fst'.prod (hin.snd'.fst'.prod (ComputableInPolyTime.snd E encBits)))
  exact ComputableInPolyTime.mapWithInput hframes hstep

private theorem computableInPolyTime_keyedBitwiseReEncrypt
    {reEnc : ℕ → List Bool → List Bool → List Bool}
    (hre : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => reEnc x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => bitwiseReEncrypt (reEnc x.1) x.2.1 x.2.2)
      (encKeyedInput encBits) encBits :=
  (computableInPolyTime_keyedBitwiseMap hre).encoding_comp

private theorem computableInPolyTime_keyedBitwiseDecrypt
    {decBit : ℕ → List Bool → List Bool → Bool}
    (hdec : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => decBit x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBool) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => bitwiseDecrypt (decBit x.1) x.2.1 x.2.2)
      (encKeyedInput encBits) encBits :=
  ComputableInPolyTime.listToBits.comp (computableInPolyTime_keyedBitwiseMap hdec)

/-- Word-level bit encoding into `F.Carrier d`: `false ↦ 0` and `true ↦ F.generator d`. -/
@[expose] def encodeGroupBit (F : PrimeOrderGroupFamily) (d : F.Desc) (b : Bool) : List Bool :=
  if b then F.encode d (F.generator d) else F.encode d 0

/-- `encodeGroupBit` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_encodeGroupBit {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {b : α → Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => encodeGroupBit F (d x) (b x)) enc encBits := by
  unfold encodeGroupBit
  exact hb.ite (F.computableInPolyTime_encode_generator hd) (F.computableInPolyTime_encode_zero hd)

/-- Membership in `Set.range (F.encode d)` holds for `encodeGroupBit F d b`. -/
theorem encodeGroupBit_mem_range (F : PrimeOrderGroupFamily) (d : F.Desc) (b : Bool) :
    encodeGroupBit F d b ∈ Set.range (F.encode d) := by
  cases b <;> exact ⟨_, rfl⟩

/-- `encodeGroupBit F d b` equals `F.encode d 0` iff `b = false`. -/
@[simp] theorem encodeGroupBit_eq_zero_iff (F : PrimeOrderGroupFamily) (d : F.Desc) (b : Bool) :
    encodeGroupBit F d b = F.encode d 0 ↔ b = false := by
  cases b
  · simp [encodeGroupBit]
  · simp [encodeGroupBit, (F.encode_injective d).eq_iff, F.generator_ne_zero d]

/-- `encodeGroupBit F d b != F.encode d 0` recovers `b`. -/
theorem bne_encodeGroupBit_zero (F : PrimeOrderGroupFamily) (d : F.Desc) (b : Bool) :
    decide (encodeGroupBit F d b ≠ F.encode d 0) = b := by
  cases b <;> simp [encodeGroupBit_eq_zero_iff]

/-- Keyed bit-encryption `IsPPTOn` helper for group-encoded ciphertexts. -/
private theorem isPPTOn_bitOfEncoded {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {encFn : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (henc : IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => encFn x.1 x.2.1 x.2.2)) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => encFn x.1 x.2.1 (encodeGroupBit F (d x.1) x.2.2)) := by
  have hrest := ComputableInPolyTime.snd encUnary (encProd encBits encBool)
  exact henc.preprocess ((ComputableInPolyTime.fst _ _).prod (hrest.fst'.prod
    (computableInPolyTime_encodeGroupBit (hd.comp (ComputableInPolyTime.fst _ _)) hrest.snd')))

/-- Keyed bit-decryption `ComputableInPolyTime` helper checking `decFn ≠ F.encode d 0`. -/
private theorem computableInPolyTime_decBitOfEncoded {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {decFn : ℕ → List Bool → List Bool → List Bool}
    (hdec : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => decFn x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => decide (decFn x.1 x.2.1 x.2.2 ≠ F.encode (d x.1) 0))
      (encKeyedInput encBits) encBool := by
  have hd1 := hd.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits))
  exact (ComputableInPolyTime.decide_not
    (ComputableInPolyTime.decide_eq' hdec (F.computableInPolyTime_encode_zero hd1))).of_enc_eq
    fun _ => by simp

/-- Shared uniform strict-PPT certificate for drawing two independent key pairs and computing a
post-processed `(pkBundle, skBundle)` pair. -/
private theorem isPPTOn_twoKeys
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {post : (ℕ × (List Bool × List Bool)) × (List Bool × List Bool) → List Bool × List Bool}
    (hkg : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hpost : ComputableInPolyTime post
      (encProd (encProd encUnary (encProd encBits encBits)) (encProd encBits encBits))
      (encProd encBits encBits)) :
    IsPPTOn encUnary (encProd encBits encBits) (fun n => do
      let keysA ← keyGen n
      let keysB ← keyGen n
      return post ((n, keysA), keysB)) := by
  let E := encProd encUnary (encProd encBits encBits)
  have hkgB : IsPPTOn E (encProd encBits encBits)
      (fun p : ℕ × (List Bool × List Bool) => keyGen p.1) :=
    hkg.preprocess (ComputableInPolyTime.fst _ _)
  have hsecond : IsPPTOn E (encProd encBits encBits)
      (fun p : ℕ × (List Bool × List Bool) => do
        let keysB ← keyGen p.1
        return post (p, keysB)) :=
    hkgB.bind_with (second := fun p keysB => pure (post (p, keysB))) hpost.isPPTOn
  exact hkg.bind_with (second := fun n keysA => do
    let keysB ← keyGen n
    return post ((n, keysA), keysB)) hsecond

/-- Shared uniform strict-PPT certificate for two-user `(pkA, pkB, rkAB)` PRE key bundles. -/
private theorem isPPTOn_preKeyBundle2
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {reKeyGen : ℕ → List Bool → List Bool → List Bool}
    (hkg : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hrk : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => reKeyGen x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits) :
    IsPPTOn encUnary (encProd encBits encBits) (fun n => do
      let keysA ← keyGen n
      let keysB ← keyGen n
      let rkAB := reKeyGen n keysA.2 keysB.2
      return (encProd encBits (encProd encBits encBits) (keysA.1, keysB.1, rkAB),
        encProd encBits encBits (keysA.2, keysB.2))) := by
  have hn := (ComputableInPolyTime.fst encUnary (encProd encBits encBits)).comp
    (ComputableInPolyTime.fst _ (encProd encBits encBits))
  have hkA := (ComputableInPolyTime.snd encUnary (encProd encBits encBits)).comp
    (ComputableInPolyTime.fst _ (encProd encBits encBits))
  have hkB := ComputableInPolyTime.snd (encProd encUnary (encProd encBits encBits))
    (encProd encBits encBits)
  have hrk' := hrk.comp (hn.prod (hkA.snd'.prod hkB.snd'))
  exact isPPTOn_twoKeys hkg ((hkA.fst'.prod (hkB.fst'.prod hrk')).encoding_comp.prod
    (hkA.snd'.prod hkB.snd').encoding_comp)

/-- Shared uniform strict-PPT certificate for `(pkB, skC, pkC, rk_{C -> B}), skB` PRE key
bundles. -/
private theorem isPPTOn_preKeyBundle1
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {reKeyGen : ℕ → List Bool → List Bool → List Bool}
    (hkg : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hrk : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => reKeyGen x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits) :
    IsPPTOn encUnary (encProd encBits encBits) (fun n => do
      let keysB ← keyGen n
      let keysC ← keyGen n
      let rkCB := reKeyGen n keysC.2 keysB.2
      return (encProd encBits (encProd encBits (encProd encBits encBits))
        (keysB.1, keysC.2, keysC.1, rkCB), keysB.2)) := by
  have hn := (ComputableInPolyTime.fst encUnary (encProd encBits encBits)).comp
    (ComputableInPolyTime.fst _ (encProd encBits encBits))
  have hkB := (ComputableInPolyTime.snd encUnary (encProd encBits encBits)).comp
    (ComputableInPolyTime.fst _ (encProd encBits encBits))
  have hkC := ComputableInPolyTime.snd (encProd encUnary (encProd encBits encBits))
    (encProd encBits encBits)
  have hrk' := hrk.comp (hn.prod (hkC.snd'.prod hkB.snd'))
  exact isPPTOn_twoKeys hkg
    ((hkB.fst'.prod (hkC.snd'.prod (hkC.fst'.prod hrk'))).encoding_comp.prod hkB.snd')

/-- Key-projection preprocessing helper for PRE encryption under `undelimit pkBundle`. -/
private theorem isPPTOn_preEncryptUndelimit {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encFn : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (henc : IsPPTOn (encKeyedInput encMsg) encBits (fun x => encFn x.1 x.2.1 x.2.2)) :
    IsPPTOn (encKeyedInput encMsg) encBits
      (fun x : ℕ × List Bool × Msg => encFn x.1 (undelimit x.2.1) x.2.2) := by
  have hrest := ComputableInPolyTime.snd encUnary (encProd encBits encMsg)
  exact henc.preprocess
    ((ComputableInPolyTime.fst _ _).prod ((ComputableInPolyTime.undelimit.comp hrest.fst').prod
      hrest.snd'))

/-- Support-level re-encryption lifting for bitwise schemes: if `reEnc rk` turns every bit
ciphertext in `encrypt₁ pk₁ b`'s support into an element accepted by `decrypt₂ sk₂` as `b`, then
`bitwiseDecrypt decrypt₂ sk₂ (bitwiseReEncrypt reEnc rk ct) = bits` for every `ct` from
`bitwiseEncrypt encrypt₁`. -/
theorem bitwiseDecrypt_bitwiseReEncrypt_bitwiseEncrypt
    {encrypt₁ : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {reEnc : List Bool → List Bool → List Bool}
    {decrypt₂ : List Bool → List Bool → Bool} {n : ℕ} {pk₁ rk sk₂ : List Bool}
    (hstep : ∀ b ct, ct ∈ (ProbComp.eval (encrypt₁ n pk₁ b)).support →
      decrypt₂ sk₂ (reEnc rk ct) = b)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bitwiseEncrypt encrypt₁ n pk₁ bits)).support) :
    bitwiseDecrypt decrypt₂ sk₂ (bitwiseReEncrypt reEnc rk ct) = bits := by
  induction bits generalizing ct with
  | nil =>
    simp only [bitwiseEncrypt, List.mapM_nil, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.support_map, PMF.support_pure, Set.image_singleton, Set.mem_singleton_iff] at hct
    rcases hct with rfl
    simp [bitwiseReEncrypt, bitwiseDecrypt]
  | cons b bs ih =>
    simp only [bitwiseEncrypt, List.mapM_cons, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.mem_support_map_iff, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hct
    obtain ⟨_, ⟨c, hc, cts, hcts, rfl⟩, rfl⟩ := hct
    have hrec : encList encBits cts ∈
        (ProbComp.eval (bitwiseEncrypt encrypt₁ n pk₁ bs)).support := by
      simp only [bitwiseEncrypt, ProbComp.eval_map, PMF.mem_support_map_iff]
      exact ⟨cts, hcts, rfl⟩
    rw [bitwiseReEncrypt_encList, bitwiseDecrypt_encList, List.map_map]
    simp only [List.map_cons, Function.comp_apply, hstep b c hc]
    congr 1
    simpa only [bitwiseReEncrypt_encList, bitwiseDecrypt_encList, List.map_map] using ih hrec

/-- For a symmetric pairing (`P.G₁ = P.G₀.self`), `P.pairEncoded` on generator multiples equals the
encoded multiple of `P.GT.generator`. -/
theorem pairEncoded_smul_smul_self (P : PairingGroupFamily) (hsym : P.G₁ = P.G₀.self)
    (d : P.G₀.Desc) (α β : ZMod (P.G₀.order d)) :
    P.pairEncoded (d, P.G₀.encode d (α • P.G₀.generator d),
        P.G₀.encode d (β • P.G₀.generator d)) =
      P.GT.encode d ((α * β) • P.GT.generator d) := by
  obtain ⟨G₀, G₁, GT, pair, hgen, pe, hpe, _⟩ := P
  dsimp only at hsym
  subst hsym
  change pe (d, G₀.encode d (α • G₀.generator d), G₀.self.encode d (β • G₀.generator d)) =
    GT.encode d ((α * β) • GT.generator d)
  rw [hpe d (α • G₀.generator d) (β • G₀.generator d)]
  have hpair : ((pair d) (α • G₀.generator d)) (β • G₀.generator d) =
      (α * β) • GT.generator d := by
    simp only [map_smul, LinearMap.smul_apply, hgen, smul_smul]
    rw [mul_comm β α]
  rw [hpair]

end SharedHelpers

/-! ### Bidirectional Blaze–Bleumer–Strauss (`BBS`) word-level scheme -/

namespace BBS

variable (F : PrimeOrderGroupFamily)

/-- Word-level `BBS` key generation for group schedule `d`: samples nonzero `a ← sampleNonzeroExp`
and returns `(encProd F.encDesc encBits (d n, encode (a • g)), encNat a)`. -/
noncomputable def bbsKeyGen (d : ℕ → F.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let a ← sampleNonzeroExp F n (d n)
  let pk := encProd F.encDesc encBits
    (d n, F.smul (d n, a, F.encode (d n) (F.generator (d n))))
  return (pk, encNat a)

/-- Word-level `BBS` re-encryption key generation from `skA` to `skB`: computes
`a⁻¹ * b mod (F.order (d n))` and encodes it as `encNat`. -/
@[expose] def bbsReKeyGen (d : ℕ → F.Desc) (n : ℕ) (skA skB : List Bool) : List Bool :=
  encNat (BinaryGcd.modInv (ofBits skA) (F.order (d n)) * ofBits skB % F.order (d n))

/-- Word-level `BBS` encryption of an encoded group element `m` under `pk`: samples randomness
`r ← sampleExp` and outputs `encProd encBits encBits (r • pkElem, m + r • g)`. -/
noncomputable def bbsEncryptEncoded (d : ℕ → F.Desc) (n : ℕ) (pk m : List Bool) :
    ProbComp (List Bool) := do
  let r ← F.sampleExp n (d n)
  let u := dropDelimited pk
  let c₁ := F.smul (d n, r, u)
  let c₂ := F.add (d n, m, F.smul (d n, r, F.encode (d n) (F.generator (d n))))
  return encProd encBits encBits (c₁, c₂)

/-- Word-level `BBS` re-encryption with key word `rk`: multiplies the first ciphertext component
by `ofBits rk`. -/
@[expose] def bbsReEncrypt (d : ℕ → F.Desc) (n : ℕ) (rk ct : List Bool) : List Bool :=
  encProd encBits encBits (F.smul (d n, ofBits rk, undelimit ct), dropDelimited ct)

/-- Word-level `BBS` decryption of ciphertext `ct` under `sk`: computes `c₂ - sk⁻¹ • c₁`. -/
@[expose] def bbsDecryptEncoded (d : ℕ → F.Desc) (n : ℕ) (sk ct : List Bool) : List Bool :=
  let invA := BinaryGcd.modInv (ofBits sk) (F.order (d n))
  groupSub F (d n) (dropDelimited ct) (F.smul (d n, invA, undelimit ct))

/-- Single-bit `BBS` encryption: maps `false ↦ 0` and `true ↦ F.generator (d n)`. -/
@[expose] noncomputable def bbsEncryptBit (d : ℕ → F.Desc) (n : ℕ) (pk : List Bool)
    (b : Bool) : ProbComp (List Bool) :=
  bbsEncryptEncoded F d n pk (encodeGroupBit F (d n) b)

/-- Single-bit `BBS` decryption: checks whether the decrypted group encoding differs from `0`. -/
@[expose] def bbsDecryptBit (d : ℕ → F.Desc) (n : ℕ) (sk ct : List Bool) : Bool :=
  decide (bbsDecryptEncoded F d n sk ct ≠ F.encode (d n) 0)

/-- Multi-bit `BBS` encryption via `Encryption.bitwiseEncrypt`. -/
noncomputable abbrev bbsWordEncrypt (d : ℕ → F.Desc) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  bitwiseEncrypt (bbsEncryptBit F d)

/-- Multi-bit `BBS` re-encryption across framed bit ciphertexts. -/
@[expose] def bbsWordReEncrypt (d : ℕ → F.Desc) (n : ℕ) (rk ct : List Bool) : List Bool :=
  bitwiseReEncrypt (bbsReEncrypt F d n) rk ct

/-- Multi-bit `BBS` decryption via `Encryption.bitwiseDecrypt`. -/
abbrev bbsWordDecrypt (d : ℕ → F.Desc) (n : ℕ) : List Bool → List Bool → List Bool :=
  bitwiseDecrypt (bbsDecryptBit F d n)

/-- Honest-delegatee PRE key-bundle generator for `BBS`: samples independent keys `(pkA, skA)` and
`(pkB, skB)` together with `rkAB = bbsReKeyGen skA skB`, exposing `(pkA, pkB, rkAB)` as the public
bundle (with `undelimit pkBundle = pkA`) and `(skA, skB)` as the secret pair. -/
noncomputable def bbsPreKeyGen (d : ℕ → F.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let keysA ← bbsKeyGen F d n
  let keysB ← bbsKeyGen F d n
  let rkAB := bbsReKeyGen F d n keysA.2 keysB.2
  return (encProd encBits (encProd encBits encBits) (keysA.1, keysB.1, rkAB),
    encProd encBits encBits (keysA.2, keysB.2))

/-- PRE-game encryption under a `bbsPreKeyGen` public bundle: encrypts under `undelimit pkBundle =
pkA`. -/
@[expose] noncomputable def bbsPreEncryptEncoded (d : ℕ → F.Desc) (n : ℕ)
    (pkBundle m : List Bool) : ProbComp (List Bool) :=
  bbsEncryptEncoded F d n (undelimit pkBundle) m

/-- Single-bit PRE-game encryption under a `bbsPreKeyGen` public bundle. -/
@[expose] noncomputable def bbsPreEncryptBit (d : ℕ → F.Desc) (n : ℕ)
    (pkBundle : List Bool) (b : Bool) : ProbComp (List Bool) :=
  bbsEncryptBit F d n (undelimit pkBundle) b

variable {F}

/-- `bbsKeyGen` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsKeyGen {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (bbsKeyGen F d) := by
  unfold bbsKeyGen
  have hn := ComputableInPolyTime.fst encUnary encNat
  have ha := ComputableInPolyTime.snd encUnary encNat
  have hd1 := hd.comp hn
  have hpk : ComputableInPolyTime
      (fun p : ℕ × ℕ => encProd F.encDesc encBits
        (d p.1, F.smul (d p.1, p.2, F.encode (d p.1) (F.generator (d p.1)))))
      (encProd encUnary encNat) encBits :=
    (hd1.prod (F.computableInPolyTime_smul.comp
      (hd1.prod (ha.prod (F.computableInPolyTime_encode_generator hd1))))).encoding_comp
  exact (isPPTOn_sampleNonzeroExp (ComputableInPolyTime.id' (encIn := encUnary)) hd).bind_with
    (hpk.prod ha.encoding_comp).isPPTOn

/-- `bbsReKeyGen` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_bbsReKeyGen {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => bbsReKeyGen F d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits := by
  unfold bbsReKeyGen
  let E := encKeyedInput encBits
  have hrest : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2) E
      (encProd encBits encBits) := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  have hord : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => F.order (d x.1)) E
      encNat :=
    F.computableInPolyTime_order.comp (hd.comp (ComputableInPolyTime.fst _ _))
  have hinv := ComputableInPolyTime.binary_modInv' (ComputableInPolyTime.bitsToNat.comp hrest.fst')
    hord
  exact (ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' hinv (ComputableInPolyTime.bitsToNat.comp hrest.snd'))
    hord).encoding_comp

/-- `bbsEncryptEncoded` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsEncryptEncoded {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => bbsEncryptEncoded F d x.1 x.2.1 x.2.2) := by
  unfold bbsEncryptEncoded
  let E := encKeyedInput encBits
  have hin := ComputableInPolyTime.fst E encNat
  have hr := ComputableInPolyTime.snd E encNat
  have hrest : ComputableInPolyTime (fun q : (ℕ × List Bool × List Bool) × ℕ => q.1.2)
      (encProd E encNat) (encProd encBits encBits) := hin.snd'
  have hd1 := hd.comp hin.fst'
  have hc₁ := F.computableInPolyTime_smul.comp
    (hd1.prod (hr.prod (ComputableInPolyTime.dropDelimited.comp hrest.fst')))
  have hc₂ := F.computableInPolyTime_add.comp (hd1.prod (hrest.snd'.prod
    (F.computableInPolyTime_smul.comp
      (hd1.prod (hr.prod (F.computableInPolyTime_encode_generator hd1))))))
  exact (F.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary (encProd encBits encBits))
    (hd.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits)))).bind_with
    (hc₁.prod hc₂).encoding_comp.isPPTOn

/-- `bbsReEncrypt` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_bbsReEncrypt {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => bbsReEncrypt F d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits := by
  unfold bbsReEncrypt
  let E := encKeyedInput encBits
  have hrest := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  have hd1 := hd.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits))
  have hc₁ := F.computableInPolyTime_smul.comp (hd1.prod
    ((ComputableInPolyTime.bitsToNat.comp hrest.fst').prod
      (ComputableInPolyTime.undelimit.comp hrest.snd')))
  exact (hc₁.prod (ComputableInPolyTime.dropDelimited.comp hrest.snd')).encoding_comp

/-- `bbsDecryptEncoded` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_bbsDecryptEncoded {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => bbsDecryptEncoded F d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits := by
  unfold bbsDecryptEncoded
  let E := encKeyedInput encBits
  have hrest := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  have hd1 := hd.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits))
  have hinv := ComputableInPolyTime.binary_modInv'
    (ComputableInPolyTime.bitsToNat.comp hrest.fst') (F.computableInPolyTime_order.comp hd1)
  have hscaled := F.computableInPolyTime_smul.comp
    (hd1.prod (hinv.prod (ComputableInPolyTime.undelimit.comp hrest.snd')))
  exact computableInPolyTime_groupSub hd1 (ComputableInPolyTime.dropDelimited.comp hrest.snd')
    hscaled

/-- `bbsEncryptBit` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsEncryptBit {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => bbsEncryptBit F d x.1 x.2.1 x.2.2) :=
  isPPTOn_bitOfEncoded hd (isPPTOn_bbsEncryptEncoded hd)

/-- `bbsDecryptBit` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_bbsDecryptBit {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => bbsDecryptBit F d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBool :=
  computableInPolyTime_decBitOfEncoded hd (computableInPolyTime_bbsDecryptEncoded hd)

/-- `bbsWordEncrypt` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsWordEncrypt {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => bbsWordEncrypt F d x.1 x.2.1 x.2.2) :=
  isPPTOn_bitwiseEncrypt (isPPTOn_bbsEncryptBit hd)

/-- `bbsWordReEncrypt` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_bbsWordReEncrypt {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => bbsWordReEncrypt F d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits :=
  computableInPolyTime_keyedBitwiseReEncrypt (computableInPolyTime_bbsReEncrypt hd)

/-- `bbsWordDecrypt` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_bbsWordDecrypt {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => bbsWordDecrypt F d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits :=
  computableInPolyTime_keyedBitwiseDecrypt (computableInPolyTime_bbsDecryptBit hd)

/-- `bbsPreKeyGen` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsPreKeyGen {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (bbsPreKeyGen F d) :=
  isPPTOn_preKeyBundle2 (isPPTOn_bbsKeyGen hd) (computableInPolyTime_bbsReKeyGen hd)

/-- `bbsPreEncryptEncoded` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsPreEncryptEncoded {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => bbsPreEncryptEncoded F d x.1 x.2.1 x.2.2) :=
  isPPTOn_preEncryptUndelimit (isPPTOn_bbsEncryptEncoded hd)

/-- `bbsPreEncryptBit` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsPreEncryptBit {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => bbsPreEncryptBit F d x.1 x.2.1 x.2.2) :=
  isPPTOn_preEncryptUndelimit (isPPTOn_bbsEncryptBit hd)

/-- Unpacking a valid `bbsKeyGen` public/secret pair gives `(a, a • g)` with `0 < a < order`. -/
theorem bbsKeyGen_spec (d : ℕ → F.Desc) (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (bbsKeyGen F d n)).support) :
    ∃ a : ℕ, 0 < a ∧ a < F.order (d n) ∧
      keys.1 = encProd F.encDesc encBits
        (d n, F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n))) ∧
      keys.2 = encNat a := by
  supp_cases hkeys [bbsKeyGen] with ⟨a, ha, rfl⟩
  obtain ⟨hpos, hlt⟩ := sampleNonzeroExp_pos_lt F n (d n) ha
  exact ⟨a, hpos, hlt, by simp only [F.smul_encode], rfl⟩

/-- Re-key specification: on keys `(a, b)` from `bbsKeyGen`, `bbsReKeyGen` produces `encNat` of
`BBS.rk (a : ZMod q) (b : ZMod q)`. -/
theorem bbsReKeyGen_spec (d : ℕ → F.Desc) (n : ℕ) {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (hB : keysB ∈ (ProbComp.eval (bbsKeyGen F d n)).support) :
    ∃ a b : ℕ, 0 < a ∧ a < F.order (d n) ∧ 0 < b ∧ b < F.order (d n) ∧
      keysA.2 = encNat a ∧ keysB.2 = encNat b ∧
      bbsReKeyGen F d n keysA.2 keysB.2 =
        encNat (BBS.rk (a : ZMod (F.order (d n))) (b : ZMod (F.order (d n)))).val := by
  obtain ⟨a, ha0, haq, _, hskA⟩ := bbsKeyGen_spec d n hA
  obtain ⟨b, hb0, hbq, _, hskB⟩ := bbsKeyGen_spec d n hB
  refine ⟨a, b, ha0, haq, hb0, hbq, hskA, hskB, ?_⟩
  have : NeZero (F.order (d n)) := ⟨(F.prime_order (d n)).ne_zero⟩
  have hinv := natCast_modInv_eq_inv (F.prime_order (d n)) ha0 haq
  simp only [bbsReKeyGen, hskA, hskB, ofBits_encNat, BBS.rk]
  rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (F.prime_order (d n)).pos)]
  congr 2
  push_cast [ZMod.natCast_mod, hinv]
  rfl

/-- Support characterization of `bbsEncryptEncoded` on an honest public key and encoded message. -/
theorem mem_support_bbsEncryptEncoded_iff (d : ℕ → F.Desc) (n : ℕ) (a : ℕ) (m : F.Carrier (d n))
    (ct : List Bool) :
    ct ∈ (ProbComp.eval (bbsEncryptEncoded F d n
        (encProd F.encDesc encBits
          (d n, F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n))))
        (F.encode (d n) m))).support ↔
      ∃ r ∈ (ProbComp.eval (F.sampleExp n (d n))).support,
        ct = encProd encBits encBits
          (F.encode (d n)
            (BBS.enc (F.generator (d n)) ((a : ZMod (F.order (d n))) • F.generator (d n)) m
              (r : ZMod (F.order (d n)))).1,
           F.encode (d n)
            (BBS.enc (F.generator (d n)) ((a : ZMod (F.order (d n))) • F.generator (d n)) m
              (r : ZMod (F.order (d n)))).2) := by
  simp only [bbsEncryptEncoded, BBS.enc, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, dropDelimited_encProd_bits,
    F.smul_encode, smul_smul, F.add_encode, eq_comm (a := ct)]

/-- Public-key distribution of `bbsKeyGen F d n`. -/
theorem eval_bbsKeyGen_fst (d : ℕ → F.Desc) (n : ℕ) :
    (ProbComp.eval (bbsKeyGen F d n)).map Prod.fst =
      (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
        PMF.pure (encProd F.encDesc encBits
          (d n, F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n)))) := by
  simp only [bbsKeyGen, pmf_norm, F.smul_encode]

/-- Output distribution of `bbsEncryptEncoded` on public key `(d n, F.encode (d n) (α • g))`. -/
theorem eval_bbsEncryptEncoded (d : ℕ → F.Desc) (n : ℕ)
    (α : ZMod (F.order (d n))) (m : List Bool) :
    ProbComp.eval (bbsEncryptEncoded F d n
        (encProd F.encDesc encBits (d n, F.encode (d n) (α • F.generator (d n)))) m) =
      (ProbComp.eval (F.sampleExp n (d n))).bind fun r =>
        PMF.pure (encProd encBits encBits
          (F.encode (d n) ((α * (r : ZMod (F.order (d n)))) • F.generator (d n)),
            F.add (d n, m, F.encode (d n) ((r : ZMod (F.order (d n))) • F.generator (d n))))) := by
  simp only [bbsEncryptEncoded, pmf_norm, dropDelimited_encProd_bits, F.smul_encode,
    smul_smul, mul_comm _ α]

/-- Public-bundle distribution of `bbsPreKeyGen F d n`. -/
theorem eval_bbsPreKeyGen_fst (d : ℕ → F.Desc) (n : ℕ) :
    (ProbComp.eval (bbsPreKeyGen F d n)).map Prod.fst =
      (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
        (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun b =>
          let pkA := encProd F.encDesc encBits
            (d n, F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n)))
          let pkB := encProd F.encDesc encBits
            (d n, F.encode (d n) ((b : ZMod (F.order (d n))) • F.generator (d n)))
          let rk := encNat (BinaryGcd.modInv a (F.order (d n)) * b % F.order (d n))
          PMF.pure (encPreTriple (pkA, pkB, rk)) := by
  simp only [bbsPreKeyGen, bbsKeyGen, bbsReKeyGen, pmf_norm, ofBits_encNat, F.smul_encode]

/-- Also expose `bbsPreEncryptEncoded` unpacking on `(pkA, pkB, rk)`. -/
theorem eval_bbsPreEncryptEncoded_bundle (d : ℕ → F.Desc) (n : ℕ)
    (pkA pkB rk m : List Bool) :
    ProbComp.eval (bbsPreEncryptEncoded F d n (encPreTriple (pkA, pkB, rk)) m) =
      ProbComp.eval (bbsEncryptEncoded F d n pkA m) := by
  simp only [bbsPreEncryptEncoded, undelimit_encProd_bits, encBits_apply]

/-- **Word-level `BBS` decryption correctness**: decrypting any ciphertext in the support of
`bbsEncryptEncoded` under `keys.1` with `keys.2` recovers `F.encode (d n) m`. -/
theorem bbsDecryptEncoded_bbsEncryptEncoded (d : ℕ → F.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (m : F.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsEncryptEncoded F d n keys.1 (F.encode (d n) m))).support) :
    bbsDecryptEncoded F d n keys.2 ct = F.encode (d n) m := by
  obtain ⟨a, ha0, haq, hpk, hsk⟩ := bbsKeyGen_spec d n hkeys
  rw [hpk] at hct
  obtain ⟨r, _, rfl⟩ := (mem_support_bbsEncryptEncoded_iff d n a m ct).mp hct
  have : Fact (F.order (d n)).Prime := ⟨F.prime_order (d n)⟩
  have hane : (a : ZMod (F.order (d n))) ≠ 0 := natCast_ne_zero_of_pos_lt ha0 haq
  have hinv := natCast_modInv_eq_inv (F.prime_order (d n)) ha0 haq
  simp only [bbsDecryptEncoded, hsk, ofBits_encNat, undelimit_encProd_bits,
    dropDelimited_encProd_bits, encBits_apply, F.smul_encode, hinv, groupSub_encode]
  exact congrArg (F.encode (d n)) (BBS.dec_enc (F.generator (d n)) m hane _)

/-- **Word-level `BBS` re-encryption identity**: applying `bbsReEncrypt` with `bbsReKeyGen skA skB`
turns a ciphertext for `A` into the corresponding `BBS.enc` ciphertext for `B`. -/
theorem bbsReEncrypt_bbsEncryptEncoded (d : ℕ → F.Desc) (n : ℕ)
    {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (hB : keysB ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (m : F.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsEncryptEncoded F d n keysA.1 (F.encode (d n) m))).support) :
    ∃ r : ZMod (F.order (d n)), ∃ b : ℕ, 0 < b ∧ b < F.order (d n) ∧ keysB.2 = encNat b ∧
      bbsReEncrypt F d n (bbsReKeyGen F d n keysA.2 keysB.2) ct =
        encProd encBits encBits
          (F.encode (d n) (BBS.enc (F.generator (d n))
            ((b : ZMod (F.order (d n))) • F.generator (d n)) m r).1,
           F.encode (d n) (BBS.enc (F.generator (d n))
            ((b : ZMod (F.order (d n))) • F.generator (d n)) m r).2) := by
  obtain ⟨a, ha0, haq, hpkA, hskA⟩ := bbsKeyGen_spec d n hA
  obtain ⟨a', b, _, _, hb0, hbq, hskA', hskB, hrk⟩ := bbsReKeyGen_spec d n hA hB
  have haeq : a' = a := encNat.injective (hskA'.symm.trans hskA)
  rw [hpkA] at hct
  obtain ⟨r, _, rfl⟩ := (mem_support_bbsEncryptEncoded_iff d n a m ct).mp hct
  have : Fact (F.order (d n)).Prime := ⟨F.prime_order (d n)⟩
  have hane : (a : ZMod (F.order (d n))) ≠ 0 := natCast_ne_zero_of_pos_lt ha0 haq
  refine ⟨r, b, hb0, hbq, hskB, ?_⟩
  simp only [bbsReEncrypt, hrk, ofBits_encNat, undelimit_encProd_bits,
    dropDelimited_encProd_bits, encBits_apply, F.smul_encode, ZMod.natCast_zmod_val, haeq]
  exact congrArg (fun p => encProd encBits encBits (F.encode (d n) p.1, F.encode (d n) p.2))
    (BBS.reEnc_enc (F.generator (d n)) m hane (b : ZMod (F.order (d n))) r)

/-- **Word-level `BBS` re-encrypted decryption correctness**: decrypting a re-encrypted ciphertext
under `keysB.2` recovers `F.encode (d n) m`. -/
theorem bbsDecryptEncoded_bbsReEncrypt_bbsEncryptEncoded (d : ℕ → F.Desc) (n : ℕ)
    {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (hB : keysB ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (m : F.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsEncryptEncoded F d n keysA.1 (F.encode (d n) m))).support) :
    bbsDecryptEncoded F d n keysB.2
        (bbsReEncrypt F d n (bbsReKeyGen F d n keysA.2 keysB.2) ct) =
      F.encode (d n) m := by
  obtain ⟨r, b, hb0, hbq, hskB, hre⟩ := bbsReEncrypt_bbsEncryptEncoded d n hA hB m hct
  have : Fact (F.order (d n)).Prime := ⟨F.prime_order (d n)⟩
  have hbne : (b : ZMod (F.order (d n))) ≠ 0 := natCast_ne_zero_of_pos_lt hb0 hbq
  have hinv := natCast_modInv_eq_inv (F.prime_order (d n)) hb0 hbq
  rw [hre]
  simp only [bbsDecryptEncoded, hskB, ofBits_encNat, undelimit_encProd_bits,
    dropDelimited_encProd_bits, encBits_apply, F.smul_encode, hinv, groupSub_encode]
  exact congrArg (F.encode (d n)) (BBS.dec_enc (F.generator (d n)) m hbne r)

/-- Single-bit `BBS` decryption recovers encrypted bits directly and after re-encryption. -/
theorem bbsDecryptBit_bbsEncryptBit (d : ℕ → F.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (b : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsEncryptBit F d n keys.1 b)).support) :
    bbsDecryptBit F d n keys.2 ct = b := by
  have hm := bbsDecryptEncoded_bbsEncryptEncoded d n hkeys (if b then F.generator (d n) else 0)
    (by cases b <;> simpa [bbsEncryptBit, encodeGroupBit] using hct)
  simp only [bbsDecryptBit, hm]
  cases b <;> simp [(F.encode_injective (d n)).eq_iff, F.generator_ne_zero (d n)]

/-- Single-bit `BBS` decryption recovers a re-encrypted ciphertext bit under `keysB.2`. -/
theorem bbsDecryptBit_bbsReEncrypt_bbsEncryptBit (d : ℕ → F.Desc) (n : ℕ)
    {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (hB : keysB ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (b : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsEncryptBit F d n keysA.1 b)).support) :
    bbsDecryptBit F d n keysB.2
        (bbsReEncrypt F d n (bbsReKeyGen F d n keysA.2 keysB.2) ct) = b := by
  have hm := bbsDecryptEncoded_bbsReEncrypt_bbsEncryptEncoded d n hA hB
    (if b then F.generator (d n) else 0)
    (by cases b <;> simpa [bbsEncryptBit, encodeGroupBit] using hct)
  simp only [bbsDecryptBit, hm]
  cases b <;> simp [(F.encode_injective (d n)).eq_iff, F.generator_ne_zero (d n)]

/-- Multi-bit `BBS` decryption correctness on direct ciphertexts. -/
theorem bbsWordDecrypt_bbsWordEncrypt (d : ℕ → F.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsWordEncrypt F d n keys.1 bits)).support) :
    bbsWordDecrypt F d n keys.2 ct = bits :=
  bitwiseDecrypt_bitwiseEncrypt (fun b _ h => bbsDecryptBit_bbsEncryptBit d n hkeys b h) bits hct

/-- Multi-bit `BBS` decryption correctness after proxy re-encryption from `keysA` to `keysB`. -/
theorem bbsWordDecrypt_bbsWordReEncrypt_bbsWordEncrypt (d : ℕ → F.Desc) (n : ℕ)
    {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (hB : keysB ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsWordEncrypt F d n keysA.1 bits)).support) :
    bbsWordDecrypt F d n keysB.2
        (bbsWordReEncrypt F d n (bbsReKeyGen F d n keysA.2 keysB.2) ct) = bits :=
  bitwiseDecrypt_bitwiseReEncrypt_bitwiseEncrypt
    (fun b _ h => bbsDecryptBit_bbsReEncrypt_bbsEncryptBit d n hA hB b h) bits hct

end BBS

/-! ### Unidirectional Ateniese–Fu–Green–Hohenberger (`AFGH`) word-level scheme -/

namespace AFGH

variable (P : PairingGroupFamily)

/-- Word-level `AFGH` key generation: samples nonzero `a` and outputs `(encProd P.G₀.encDesc encBits
(d n, encode (a • g₀)), encNat a)`. -/
noncomputable abbrev afghKeyGen (d : ℕ → P.G₀.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) :=
  BBS.bbsKeyGen P.G₀ d n

/-- Word-level `AFGH` re-encryption key from `skA` to `skB`: computes
`P.G₀.encode d ((a⁻¹ * b) • g₀)` in `G₀`. -/
@[expose] def afghReKeyGen (d : ℕ → P.G₀.Desc) (n : ℕ) (skA skB : List Bool) : List Bool :=
  let k := BinaryGcd.modInv (ofBits skA) (P.G₀.order (d n)) * ofBits skB % P.G₀.order (d n)
  P.G₀.smul (d n, k, P.G₀.encode (d n) (P.G₀.generator (d n)))

/-- Derived target-group public key `e(pk, g₀)` for level-1 `AFGH` encryption. -/
@[expose] def afghTargetPk (d : ℕ → P.G₀.Desc) (n : ℕ) (pk : List Bool) : List Bool :=
  P.pairEncoded (d n, dropDelimited pk, P.G₀.encode (d n) (P.G₀.generator (d n)))

/-- Word-level `AFGH` level-1 encryption of an encoded target-group element `m` under `pk`: `BBS`
encryption in `P.GT` under `afghTargetPk P d n pk`. -/
noncomputable def afghEncrypt₁Encoded (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pk m : List Bool) : ProbComp (List Bool) :=
  BBS.bbsEncryptEncoded P.GT.toFamily d n
    (encProd P.G₀.encDesc encBits (d n, afghTargetPk P d n pk)) m

/-- Word-level `AFGH` level-1 decryption under `sk`: `BBS` decryption in `P.GT`. -/
abbrev afghDecrypt₁Encoded (d : ℕ → P.G₀.Desc) (n : ℕ) (sk ct : List Bool) :
    List Bool :=
  BBS.bbsDecryptEncoded P.GT.toFamily d n sk ct

/-- Word-level `AFGH` level-2 encryption of an encoded target-group element `m` under `pk`:
samples `r ← sampleExp` and outputs `(r • pkElem, m + r • gT)`. -/
noncomputable def afghEncrypt₂Encoded (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pk m : List Bool) : ProbComp (List Bool) := do
  let r ← P.G₀.sampleExp n (d n)
  let c₁ := P.G₀.smul (d n, r, dropDelimited pk)
  let c₂ := P.GT.toFamily.add
    (d n, m, P.GT.toFamily.smul (d n, r, P.GT.toFamily.encode (d n) (P.GT.generator (d n))))
  return encProd encBits encBits (c₁, c₂)

/-- Word-level `AFGH` re-encryption from level-2 to level-1: pairs the first component with `rk`. -/
@[expose] def afghReEncrypt (d : ℕ → P.G₀.Desc) (n : ℕ) (rk ct : List Bool) : List Bool :=
  encProd encBits encBits (P.pairEncoded (d n, undelimit ct, rk), dropDelimited ct)

/-- Collusion weak key `b⁻¹ • rk = a⁻¹ • g₀` recovered by proxy + delegatee `skB`. -/
@[expose] def afghColludeWeakKey (d : ℕ → P.G₀.Desc) (n : ℕ) (skB rk : List Bool) : List Bool :=
  P.G₀.smul (d n, BinaryGcd.modInv (ofBits skB) (P.G₀.order (d n)), rk)

/-- Weak level-2 decryption using `w = a⁻¹ • g₀`: computes `c₂ - pair c₁ w`. -/
@[expose] def afghDecrypt₂WeakEncoded (d : ℕ → P.G₀.Desc) (n : ℕ) (w ct : List Bool) :
    List Bool :=
  groupSub P.GT.toFamily (d n) (dropDelimited ct) (P.pairEncoded (d n, undelimit ct, w))

/-- Honest level-2 decryption under `sk = encNat a`: computes `c₂ - a⁻¹ • pair c₁ g₀`. -/
@[expose] def afghDecrypt₂Encoded (d : ℕ → P.G₀.Desc) (n : ℕ) (sk ct : List Bool) : List Bool :=
  let invA := BinaryGcd.modInv (ofBits sk) (P.G₀.order (d n))
  let p := P.pairEncoded (d n, undelimit ct, P.G₀.encode (d n) (P.G₀.generator (d n)))
  groupSub P.GT.toFamily (d n) (dropDelimited ct) (P.GT.toFamily.smul (d n, invA, p))

/-- Single-bit `AFGH` level-1 encryption (`false ↦ 0`, `true ↦ gT`). -/
@[expose] noncomputable def afghEncryptBit₁ (d : ℕ → P.G₀.Desc) (n : ℕ) (pk : List Bool)
    (b : Bool) : ProbComp (List Bool) :=
  afghEncrypt₁Encoded P d n pk (encodeGroupBit P.GT.toFamily (d n) b)

/-- Single-bit `AFGH` level-2 encryption (`false ↦ 0`, `true ↦ gT`). -/
@[expose] noncomputable def afghEncryptBit₂ (d : ℕ → P.G₀.Desc) (n : ℕ) (pk : List Bool)
    (b : Bool) : ProbComp (List Bool) :=
  afghEncrypt₂Encoded P d n pk (encodeGroupBit P.GT.toFamily (d n) b)

/-- Single-bit `AFGH` level-1 decryption. -/
abbrev afghDecryptBit₁ (d : ℕ → P.G₀.Desc) (n : ℕ) (sk ct : List Bool) : Bool :=
  BBS.bbsDecryptBit P.GT.toFamily d n sk ct

/-- Single-bit `AFGH` level-2 decryption. -/
@[expose] def afghDecryptBit₂ (d : ℕ → P.G₀.Desc) (n : ℕ) (sk ct : List Bool) : Bool :=
  decide (afghDecrypt₂Encoded P d n sk ct ≠ P.GT.encode (d n) 0)

/-- Multi-bit `AFGH` level-1 encryption. -/
noncomputable abbrev afghWordEncrypt₁ (d : ℕ → P.G₀.Desc) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  bitwiseEncrypt (afghEncryptBit₁ P d)

/-- Multi-bit `AFGH` level-2 encryption. -/
noncomputable abbrev afghWordEncrypt₂ (d : ℕ → P.G₀.Desc) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  bitwiseEncrypt (afghEncryptBit₂ P d)

/-- Multi-bit `AFGH` re-encryption across framed level-2 bit ciphertexts. -/
@[expose] def afghWordReEncrypt (d : ℕ → P.G₀.Desc) (n : ℕ) (rk ct : List Bool) : List Bool :=
  bitwiseReEncrypt (afghReEncrypt P d n) rk ct

/-- Multi-bit `AFGH` level-1 decryption. -/
abbrev afghWordDecrypt₁ (d : ℕ → P.G₀.Desc) (n : ℕ) :
    List Bool → List Bool → List Bool :=
  bitwiseDecrypt (afghDecryptBit₁ P d n)

/-- Multi-bit `AFGH` level-2 decryption. -/
abbrev afghWordDecrypt₂ (d : ℕ → P.G₀.Desc) (n : ℕ) :
    List Bool → List Bool → List Bool :=
  bitwiseDecrypt (afghDecryptBit₂ P d n)

/-- Level-1 PRE key-bundle generator: samples target delegatee `keysB` and corrupted delegator
`keysC`, returning `(encProd encBits (encProd encBits (encProd encBits encBits))
(pkB, skC, pkC, rk_{C -> B}), skB)` with `undelimit pkBundle = pkB`. -/
noncomputable def afghLevel1PreKeyGen (d : ℕ → P.G₀.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let keysB ← afghKeyGen P d n
  let keysC ← afghKeyGen P d n
  let rkCB := afghReKeyGen P d n keysC.2 keysB.2
  return (encProd encBits (encProd encBits (encProd encBits encBits))
    (keysB.1, keysC.2, keysC.1, rkCB), keysB.2)

/-- Level-1 PRE encryption under `afghLevel1PreKeyGen`'s public bundle. -/
@[expose] noncomputable def afghLevel1PreEncryptEncoded (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pkBundle m : List Bool) : ProbComp (List Bool) :=
  afghEncrypt₁Encoded P d n (undelimit pkBundle) m

/-- Single-bit level-1 PRE encryption under `afghLevel1PreKeyGen`'s public bundle. -/
@[expose] noncomputable def afghLevel1PreEncryptBit (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pkBundle : List Bool) (b : Bool) : ProbComp (List Bool) :=
  afghEncryptBit₁ P d n (undelimit pkBundle) b

/-- Level-2 PRE key-bundle generator: samples delegator `keysA` and honest delegatee `keysB`,
returning `(encProd encBits (encProd encBits encBits) (pkA, pkB, rk_{A -> B}), encProd encBits
encBits (skA, skB))` with `undelimit pkBundle = pkA`. -/
noncomputable def afghLevel2PreKeyGen (d : ℕ → P.G₀.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let keysA ← afghKeyGen P d n
  let keysB ← afghKeyGen P d n
  let rkAB := afghReKeyGen P d n keysA.2 keysB.2
  return (encProd encBits (encProd encBits encBits) (keysA.1, keysB.1, rkAB),
    encProd encBits encBits (keysA.2, keysB.2))

/-- Level-2 PRE encryption under `afghLevel2PreKeyGen`'s public bundle. -/
@[expose] noncomputable def afghLevel2PreEncryptEncoded (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pkBundle m : List Bool) : ProbComp (List Bool) :=
  afghEncrypt₂Encoded P d n (undelimit pkBundle) m

/-- Single-bit level-2 PRE encryption under `afghLevel2PreKeyGen`'s public bundle. -/
@[expose] noncomputable def afghLevel2PreEncryptBit (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pkBundle : List Bool) (b : Bool) : ProbComp (List Bool) :=
  afghEncryptBit₂ P d n (undelimit pkBundle) b

variable {P}

/-- `afghReKeyGen` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghReKeyGen {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => afghReKeyGen P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits := by
  unfold afghReKeyGen
  let E := encKeyedInput encBits
  have hrest := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  have hd1 := hd.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits))
  have hord := P.G₀.computableInPolyTime_order.comp hd1
  have hk := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_modInv' (ComputableInPolyTime.bitsToNat.comp hrest.fst') hord)
      (ComputableInPolyTime.bitsToNat.comp hrest.snd')) hord
  exact P.G₀.computableInPolyTime_smul.comp
    (hd1.prod (hk.prod (P.G₀.computableInPolyTime_encode_generator hd1)))

/-- `afghTargetPk` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghTargetPk {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime (fun x : ℕ × List Bool => afghTargetPk P d x.1 x.2)
      (encProd encUnary encBits) encBits := by
  unfold afghTargetPk
  have hd1 := hd.comp (ComputableInPolyTime.fst encUnary encBits)
  have hpk := ComputableInPolyTime.dropDelimited.comp (ComputableInPolyTime.snd encUnary encBits)
  exact P.computableInPolyTime_pairEncoded.comp
    (hd1.prod (hpk.prod (P.G₀.computableInPolyTime_encode_generator hd1)))

/-- `afghEncrypt₁Encoded` is uniformly strict PPT whenever `d` is. -/
theorem isPPTOn_afghEncrypt₁Encoded {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => afghEncrypt₁Encoded P d x.1 x.2.1 x.2.2) := by
  unfold afghEncrypt₁Encoded
  let E := encKeyedInput encBits
  have hrest := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  have hn := ComputableInPolyTime.fst encUnary (encProd encBits encBits)
  have htpk := (computableInPolyTime_afghTargetPk (P := P) hd).comp (hn.prod hrest.fst')
  have hpk : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool =>
      encProd P.G₀.encDesc encBits (d x.1, afghTargetPk P d x.1 x.2.1)) E encBits :=
    ((hd.comp hn).prod htpk).encoding_comp
  exact (BBS.isPPTOn_bbsEncryptEncoded (F := P.GT.toFamily) hd).preprocess
    (hn.prod (hpk.prod hrest.snd'))

/-- `afghEncrypt₂Encoded` is uniformly strict PPT whenever `d` is. -/
theorem isPPTOn_afghEncrypt₂Encoded {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => afghEncrypt₂Encoded P d x.1 x.2.1 x.2.2) := by
  unfold afghEncrypt₂Encoded
  let E := encKeyedInput encBits
  have hin := ComputableInPolyTime.fst E encNat
  have hr := ComputableInPolyTime.snd E encNat
  have hrest : ComputableInPolyTime (fun q : (ℕ × List Bool × List Bool) × ℕ => q.1.2)
      (encProd E encNat) (encProd encBits encBits) := hin.snd'
  have hd1 := hd.comp hin.fst'
  have hc₁ := P.G₀.computableInPolyTime_smul.comp
    (hd1.prod (hr.prod (ComputableInPolyTime.dropDelimited.comp hrest.fst')))
  have hc₂ := P.GT.toFamily.computableInPolyTime_add.comp (hd1.prod (hrest.snd'.prod
    (P.GT.toFamily.computableInPolyTime_smul.comp
      (hd1.prod (hr.prod (P.GT.toFamily.computableInPolyTime_encode_generator hd1))))))
  exact (P.G₀.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary (encProd encBits encBits))
    (hd.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits)))).bind_with
    (hc₁.prod hc₂).encoding_comp.isPPTOn

/-- `afghReEncrypt` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghReEncrypt {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghReEncrypt P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits := by
  unfold afghReEncrypt
  have hrest := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  have hd1 := hd.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits))
  have hc₁ := P.computableInPolyTime_pairEncoded.comp
    (hd1.prod ((ComputableInPolyTime.undelimit.comp hrest.snd').prod hrest.fst'))
  exact (hc₁.prod (ComputableInPolyTime.dropDelimited.comp hrest.snd')).encoding_comp

/-- `afghColludeWeakKey` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghColludeWeakKey {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghColludeWeakKey P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits := by
  unfold afghColludeWeakKey
  have hrest := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  have hd1 := hd.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits))
  have hinv := ComputableInPolyTime.binary_modInv'
    (ComputableInPolyTime.bitsToNat.comp hrest.fst') (P.G₀.computableInPolyTime_order.comp hd1)
  exact P.G₀.computableInPolyTime_smul.comp (hd1.prod (hinv.prod hrest.snd'))

/-- `afghDecrypt₂WeakEncoded` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghDecrypt₂WeakEncoded {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghDecrypt₂WeakEncoded P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits := by
  unfold afghDecrypt₂WeakEncoded
  have hrest := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  have hd1 := hd.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits))
  have hp := P.computableInPolyTime_pairEncoded.comp
    (hd1.prod ((ComputableInPolyTime.undelimit.comp hrest.snd').prod hrest.fst'))
  exact computableInPolyTime_groupSub hd1 (ComputableInPolyTime.dropDelimited.comp hrest.snd') hp

/-- `afghDecrypt₂Encoded` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghDecrypt₂Encoded {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghDecrypt₂Encoded P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits := by
  unfold afghDecrypt₂Encoded
  have hrest := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  have hd1 := hd.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits))
  have hinv := ComputableInPolyTime.binary_modInv'
    (ComputableInPolyTime.bitsToNat.comp hrest.fst') (P.G₀.computableInPolyTime_order.comp hd1)
  have hp := P.computableInPolyTime_pairEncoded.comp (hd1.prod
    ((ComputableInPolyTime.undelimit.comp hrest.snd').prod
      (P.G₀.computableInPolyTime_encode_generator hd1)))
  have hscaled := P.GT.toFamily.computableInPolyTime_smul.comp (hd1.prod (hinv.prod hp))
  exact computableInPolyTime_groupSub hd1 (ComputableInPolyTime.dropDelimited.comp hrest.snd')
    hscaled

/-- `afghEncryptBit₁` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_afghEncryptBit₁ {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => afghEncryptBit₁ P d x.1 x.2.1 x.2.2) :=
  isPPTOn_bitOfEncoded (F := P.GT.toFamily) hd (isPPTOn_afghEncrypt₁Encoded hd)

/-- `afghEncryptBit₂` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_afghEncryptBit₂ {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => afghEncryptBit₂ P d x.1 x.2.1 x.2.2) :=
  isPPTOn_bitOfEncoded (F := P.GT.toFamily) hd (isPPTOn_afghEncrypt₂Encoded hd)

/-- `afghDecryptBit₂` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghDecryptBit₂ {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghDecryptBit₂ P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBool :=
  computableInPolyTime_decBitOfEncoded (F := P.GT.toFamily) hd
    (computableInPolyTime_afghDecrypt₂Encoded hd)

/-- `afghWordEncrypt₁` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_afghWordEncrypt₁ {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => afghWordEncrypt₁ P d x.1 x.2.1 x.2.2) :=
  isPPTOn_bitwiseEncrypt (isPPTOn_afghEncryptBit₁ hd)

/-- `afghWordEncrypt₂` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_afghWordEncrypt₂ {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => afghWordEncrypt₂ P d x.1 x.2.1 x.2.2) :=
  isPPTOn_bitwiseEncrypt (isPPTOn_afghEncryptBit₂ hd)

/-- `afghWordReEncrypt` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghWordReEncrypt {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghWordReEncrypt P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits :=
  computableInPolyTime_keyedBitwiseReEncrypt (computableInPolyTime_afghReEncrypt hd)

/-- `afghWordDecrypt₂` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghWordDecrypt₂ {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghWordDecrypt₂ P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits :=
  computableInPolyTime_keyedBitwiseDecrypt (computableInPolyTime_afghDecryptBit₂ hd)

/-- `afghLevel1PreKeyGen` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_afghLevel1PreKeyGen {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (afghLevel1PreKeyGen P d) :=
  isPPTOn_preKeyBundle1 (BBS.isPPTOn_bbsKeyGen (F := P.G₀) hd)
    (computableInPolyTime_afghReKeyGen hd)

/-- `afghLevel1PreEncryptEncoded` is uniformly strict PPT whenever `d` is. -/
theorem isPPTOn_afghLevel1PreEncryptEncoded {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => afghLevel1PreEncryptEncoded P d x.1 x.2.1 x.2.2) :=
  isPPTOn_preEncryptUndelimit (isPPTOn_afghEncrypt₁Encoded hd)

/-- `afghLevel1PreEncryptBit` is uniformly strict PPT whenever `d` is. -/
theorem isPPTOn_afghLevel1PreEncryptBit {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => afghLevel1PreEncryptBit P d x.1 x.2.1 x.2.2) :=
  isPPTOn_preEncryptUndelimit (isPPTOn_afghEncryptBit₁ hd)

/-- `afghLevel2PreKeyGen` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_afghLevel2PreKeyGen {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (afghLevel2PreKeyGen P d) :=
  isPPTOn_preKeyBundle2 (BBS.isPPTOn_bbsKeyGen (F := P.G₀) hd)
    (computableInPolyTime_afghReKeyGen hd)

/-- `afghLevel2PreEncryptEncoded` is uniformly strict PPT whenever `d` is. -/
theorem isPPTOn_afghLevel2PreEncryptEncoded {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => afghLevel2PreEncryptEncoded P d x.1 x.2.1 x.2.2) :=
  isPPTOn_preEncryptUndelimit (isPPTOn_afghEncrypt₂Encoded hd)

/-- `afghLevel2PreEncryptBit` is uniformly strict PPT whenever `d` is. -/
theorem isPPTOn_afghLevel2PreEncryptBit {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => afghLevel2PreEncryptBit P d x.1 x.2.1 x.2.2) :=
  isPPTOn_preEncryptUndelimit (isPPTOn_afghEncryptBit₂ hd)

private theorem afghTargetPk_spec (hsym : P.G₁ = P.G₀.self) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) :
    afghTargetPk P (fun _ => d) 0 (encProd P.G₀.encDesc encBits
        (d, P.G₀.encode d (α • P.G₀.generator d))) =
      P.GT.encode d (α • P.GT.generator d) := by
  simpa only [afghTargetPk, dropDelimited_encProd_bits, one_smul, mul_one] using
    pairEncoded_smul_smul_self P hsym d α 1

/-- Support characterization of `afghEncrypt₁Encoded` on an honest public key `(d n, a • g₀)`. -/
theorem mem_support_afghEncrypt₁Encoded_iff (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (a : ℕ) (m : P.GT.Carrier (d n)) (ct : List Bool) :
    ct ∈ (ProbComp.eval (afghEncrypt₁Encoded P d n
        (encProd P.G₀.encDesc encBits
          (d n, P.G₀.encode (d n) ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n))))
        (P.GT.encode (d n) m))).support ↔
      ∃ r ∈ (ProbComp.eval (P.G₀.sampleExp n (d n))).support,
        ct = encProd encBits encBits
          (P.GT.encode (d n)
            (BBS.enc (P.GT.generator (d n))
              ((a : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)) m
              (r : ZMod (P.G₀.order (d n)))).1,
           P.GT.encode (d n)
            (BBS.enc (P.GT.generator (d n))
              ((a : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)) m
              (r : ZMod (P.G₀.order (d n)))).2) := by
  have htpk :
      afghTargetPk P d n (encProd P.G₀.encDesc encBits
          (d n, P.G₀.encode (d n) ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))) =
        P.GT.encode (d n) ((a : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)) :=
    afghTargetPk_spec hsym (d n) (a : ZMod (P.G₀.order (d n)))
  simpa only [afghEncrypt₁Encoded, htpk, PrimeOrderGroupFamily.sampleExp,
    PrimeOrderGroupFamily.Companion.toFamily] using
    BBS.mem_support_bbsEncryptEncoded_iff (F := P.GT.toFamily) d n a m ct

@[simp] private theorem smul_gt (d : P.G₀.Desc) (k : ℕ) (x : P.GT.Carrier d) :
    P.GT.smul (d, k, P.GT.encode d x) =
      P.GT.encode d ((k : ZMod (P.G₀.order d)) • x) :=
  P.GT.smul_encode d k x

@[simp] private theorem groupSub_gt (d : P.G₀.Desc) (y x : P.GT.Carrier d) :
    groupSub P.GT.toFamily d (P.GT.encode d y) (P.GT.encode d x) = P.GT.encode d (y - x) :=
  groupSub_encode P.GT.toFamily d y x

/-- **Word-level `AFGH` level-1 decryption correctness** for symmetric pairing `P`. -/
theorem afghDecrypt₁Encoded_afghEncrypt₁Encoded (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc)
    (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (m : P.GT.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncrypt₁Encoded P d n keys.1 (P.GT.encode (d n) m))).support) :
    afghDecrypt₁Encoded P d n keys.2 ct = P.GT.encode (d n) m := by
  obtain ⟨a, ha0, haq, hpk, hsk⟩ := BBS.bbsKeyGen_spec d n hkeys
  rw [hpk] at hct
  obtain ⟨r, _, rfl⟩ := (mem_support_afghEncrypt₁Encoded_iff hsym d n a m ct).mp hct
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  have hane : (a : ZMod (P.G₀.order (d n))) ≠ 0 := natCast_ne_zero_of_pos_lt ha0 haq
  have hinv := natCast_modInv_eq_inv (P.G₀.prime_order (d n)) ha0 haq
  simp only [afghDecrypt₁Encoded, BBS.bbsDecryptEncoded, hsk, ofBits_encNat,
    undelimit_encProd_bits, dropDelimited_encProd_bits, encBits_apply, smul_gt, hinv, groupSub_gt]
  exact congrArg (P.GT.encode (d n)) (BBS.dec_enc (P.GT.generator (d n)) m hane _)

/-- Support characterization of `afghEncrypt₂Encoded` on an honest public key `(d n, a • g₀)`. -/
theorem mem_support_afghEncrypt₂Encoded_iff (d : ℕ → P.G₀.Desc) (n : ℕ)
    (a : ℕ) (m : P.GT.Carrier (d n)) (ct : List Bool) :
    ct ∈ (ProbComp.eval (afghEncrypt₂Encoded P d n
        (encProd P.G₀.encDesc encBits
          (d n, P.G₀.encode (d n) ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n))))
        (P.GT.encode (d n) m))).support ↔
      ∃ r ∈ (ProbComp.eval (P.G₀.sampleExp n (d n))).support,
        ct = encProd encBits encBits
          (P.G₀.encode (d n) ((r : ZMod (P.G₀.order (d n))) •
              ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n))),
           P.GT.encode (d n) (m + (r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n))) := by
  simp only [afghEncrypt₂Encoded, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, dropDelimited_encProd_bits,
    P.G₀.smul_encode, PrimeOrderGroupFamily.Companion.toFamily, P.GT.smul_encode, P.GT.add_encode,
    eq_comm (a := ct)]

/-- Output distribution of `afghEncrypt₁Encoded` on `(d n, P.G₀.encode (d n) (α • g₀))`. -/
theorem eval_afghEncrypt₁Encoded (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (α : ZMod (P.G₀.order (d n))) (m : List Bool) :
    ProbComp.eval (afghEncrypt₁Encoded P d n
        (encProd P.G₀.encDesc encBits (d n, P.G₀.encode (d n) (α • P.G₀.generator (d n)))) m) =
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
        PMF.pure (encProd encBits encBits
          (P.GT.encode (d n) ((α * (r : ZMod (P.G₀.order (d n)))) • P.GT.generator (d n)),
            P.GT.toFamily.add (d n, m,
              P.GT.encode (d n) ((r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n))))) := by
  have htpk :
      afghTargetPk P d n (encProd P.G₀.encDesc encBits
          (d n, P.G₀.encode (d n) (α • P.G₀.generator (d n)))) =
        P.GT.encode (d n) (α • P.GT.generator (d n)) := by
    simpa only [afghTargetPk, dropDelimited_encProd_bits, one_smul, mul_one] using
      pairEncoded_smul_smul_self P hsym (d n) α 1
  simpa only [afghEncrypt₁Encoded, htpk, PrimeOrderGroupFamily.sampleExp,
    PrimeOrderGroupFamily.Companion.toFamily] using
    BBS.eval_bbsEncryptEncoded (F := P.GT.toFamily) d n α m

/-- Output distribution of `afghEncrypt₂Encoded` on public key `(d n, P.G₀.encode (d n) u)`. -/
theorem eval_afghEncrypt₂Encoded (d : ℕ → P.G₀.Desc) (n : ℕ)
    (u : P.G₀.Carrier (d n)) (m : List Bool) :
    ProbComp.eval (afghEncrypt₂Encoded P d n
        (encProd P.G₀.encDesc encBits (d n, P.G₀.encode (d n) u)) m) =
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
        PMF.pure (encProd encBits encBits
          (P.G₀.encode (d n) ((r : ZMod (P.G₀.order (d n))) • u),
            P.GT.toFamily.add (d n, m,
              P.GT.encode (d n) ((r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n))))) := by
  simp only [afghEncrypt₂Encoded, pmf_norm, dropDelimited_encProd_bits, P.G₀.smul_encode, smul_gt]

/-- Unpacking `afghLevel1PreEncryptEncoded` on a 4-tuple bundle `(pkB, skC, pkC, rk)`. -/
theorem eval_afghLevel1PreEncryptEncoded_bundle (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pkB skC pkC rk m : List Bool) :
    ProbComp.eval (afghLevel1PreEncryptEncoded P d n (encPreQuad (pkB, skC, pkC, rk)) m) =
      ProbComp.eval (afghEncrypt₁Encoded P d n pkB m) := by
  simp only [afghLevel1PreEncryptEncoded, undelimit_encProd_bits, encBits_apply]

/-- Unpacking `afghLevel2PreEncryptEncoded` on a 3-tuple bundle `(pkA, pkB, rk)`. -/
theorem eval_afghLevel2PreEncryptEncoded_bundle (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pkA pkB rk m : List Bool) :
    ProbComp.eval (afghLevel2PreEncryptEncoded P d n (encPreTriple (pkA, pkB, rk)) m) =
      ProbComp.eval (afghEncrypt₂Encoded P d n pkA m) := by
  simp only [afghLevel2PreEncryptEncoded, undelimit_encProd_bits, encBits_apply]

/-- Public-bundle distribution of `afghLevel1PreKeyGen P d n` in `ZMod q` form. -/
theorem eval_afghLevel1PreKeyGen_fst (d : ℕ → P.G₀.Desc) (n : ℕ) :
    (ProbComp.eval (afghLevel1PreKeyGen P d n)).map Prod.fst =
      (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun b =>
        (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun c =>
          let pkB := encProd P.G₀.encDesc encBits
            (d n, P.G₀.encode (d n) ((b : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
          let pkC := encProd P.G₀.encDesc encBits
            (d n, P.G₀.encode (d n) ((c : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
          let rk := P.G₀.encode (d n)
            (((c : ZMod (P.G₀.order (d n)))⁻¹ * (b : ZMod (P.G₀.order (d n)))) •
              P.G₀.generator (d n))
          PMF.pure (encPreQuad (pkB, encNat c, pkC, rk)) := by
  simp only [afghLevel1PreKeyGen, afghKeyGen, BBS.bbsKeyGen, afghReKeyGen, pmf_norm, ofBits_encNat,
    P.G₀.smul_encode]
  refine PMF.bind_congr_on_support _ _ _ fun b _ =>
    PMF.bind_congr_on_support _ _ _ fun c hc => ?_
  obtain ⟨hc0, hcq⟩ := sampleNonzeroExp_pos_lt P.G₀ n (d n) hc
  have hinv := natCast_modInv_eq_inv (P.G₀.prime_order (d n)) hc0 hcq
  have hq : ((BinaryGcd.modInv c (P.G₀.order (d n)) * b % P.G₀.order (d n) : ℕ) :
      ZMod (P.G₀.order (d n))) = (c : ZMod (P.G₀.order (d n)))⁻¹ * b := by
    push_cast [ZMod.natCast_mod, hinv]; rfl
  rw [hq]

/-- Public-bundle distribution of `afghLevel2PreKeyGen P d n` in `ZMod q` form. -/
theorem eval_afghLevel2PreKeyGen_fst (d : ℕ → P.G₀.Desc) (n : ℕ) :
    (ProbComp.eval (afghLevel2PreKeyGen P d n)).map Prod.fst =
      (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
        (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun b =>
          let pkA := encProd P.G₀.encDesc encBits
            (d n, P.G₀.encode (d n) ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
          let pkB := encProd P.G₀.encDesc encBits
            (d n, P.G₀.encode (d n) ((b : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
          let rk := P.G₀.encode (d n)
            (((a : ZMod (P.G₀.order (d n)))⁻¹ * (b : ZMod (P.G₀.order (d n)))) •
              P.G₀.generator (d n))
          PMF.pure (encPreTriple (pkA, pkB, rk)) := by
  simp only [afghLevel2PreKeyGen, afghKeyGen, BBS.bbsKeyGen, afghReKeyGen, pmf_norm, ofBits_encNat,
    P.G₀.smul_encode]
  refine PMF.bind_congr_on_support _ _ _ fun a ha =>
    PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  obtain ⟨ha0, haq⟩ := sampleNonzeroExp_pos_lt P.G₀ n (d n) ha
  have hinv := natCast_modInv_eq_inv (P.G₀.prime_order (d n)) ha0 haq
  have hq : ((BinaryGcd.modInv a (P.G₀.order (d n)) * b % P.G₀.order (d n) : ℕ) :
      ZMod (P.G₀.order (d n))) = (a : ZMod (P.G₀.order (d n)))⁻¹ * b := by
    push_cast [ZMod.natCast_mod, hinv]; rfl
  rw [hq]

/-- **Word-level `AFGH` re-encryption identity**: `afghReEncrypt` turns a level-2 ciphertext under
`keysA` into the exact corresponding level-1 `BBS` ciphertext under `keysB` in `P.GT`. -/
theorem afghReEncrypt_afghEncrypt₂Encoded (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (hB : keysB ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (m : P.GT.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncrypt₂Encoded P d n keysA.1 (P.GT.encode (d n) m))).support) :
    ∃ r : ZMod (P.G₀.order (d n)), ∃ b : ℕ, 0 < b ∧ b < P.G₀.order (d n) ∧ keysB.2 = encNat b ∧
      afghReEncrypt P d n (afghReKeyGen P d n keysA.2 keysB.2) ct =
        encProd encBits encBits
          (P.GT.encode (d n)
            (BBS.enc (P.GT.generator (d n))
              ((b : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)) m r).1,
           P.GT.encode (d n)
            (BBS.enc (P.GT.generator (d n))
              ((b : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)) m r).2) := by
  obtain ⟨a, ha0, haq, hpkA, hskA⟩ := BBS.bbsKeyGen_spec d n hA
  obtain ⟨b, hb0, hbq, _, hskB⟩ := BBS.bbsKeyGen_spec d n hB
  rw [hpkA] at hct
  obtain ⟨r, _, rfl⟩ := (mem_support_afghEncrypt₂Encoded_iff d n a m ct).mp hct
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  have hane : (a : ZMod (P.G₀.order (d n))) ≠ 0 := natCast_ne_zero_of_pos_lt ha0 haq
  have hinv := natCast_modInv_eq_inv (P.G₀.prime_order (d n)) ha0 haq
  refine ⟨r, b, hb0, hbq, hskB, ?_⟩
  simp only [afghReEncrypt, afghReKeyGen, hskA, hskB, ofBits_encNat, undelimit_encProd_bits,
    dropDelimited_encProd_bits, encBits_apply, P.G₀.smul_encode, smul_smul]
  rw [pairEncoded_smul_smul_self P hsym]
  let q := P.G₀.order (d n)
  have hk : ((r : ZMod q) * (a : ZMod q)) *
      (((BinaryGcd.modInv a q * b) % q : ℕ) : ZMod q) = (r : ZMod q) * (b : ZMod q) := by
    push_cast [ZMod.natCast_mod]
    rw [hinv]
    calc (r : ZMod q) * (a : ZMod q) * ((a : ZMod q)⁻¹ * (b : ZMod q))
        = (a : ZMod q)⁻¹ * (a : ZMod q) * ((r : ZMod q) * (b : ZMod q)) := by ring
      _ = (r : ZMod q) * (b : ZMod q) := by rw [inv_mul_cancel₀ hane, one_mul]
  rw [hk]
  simp only [BBS.enc, smul_smul]

/-- **Word-level `AFGH` re-encrypted decryption correctness**: level-1 decryption under `keysB.2`
of a re-encrypted level-2 ciphertext recovers `P.GT.encode (d n) m`. -/
theorem afghDecrypt₁Encoded_afghReEncrypt_afghEncrypt₂Encoded (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (n : ℕ) {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (hB : keysB ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (m : P.GT.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncrypt₂Encoded P d n keysA.1 (P.GT.encode (d n) m))).support) :
    afghDecrypt₁Encoded P d n keysB.2
        (afghReEncrypt P d n (afghReKeyGen P d n keysA.2 keysB.2) ct) =
      P.GT.encode (d n) m := by
  obtain ⟨r, b, hb0, hbq, hskB, hre⟩ :=
    afghReEncrypt_afghEncrypt₂Encoded hsym d n hA hB m hct
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  have hbne : (b : ZMod (P.G₀.order (d n))) ≠ 0 := natCast_ne_zero_of_pos_lt hb0 hbq
  have hinv := natCast_modInv_eq_inv (P.G₀.prime_order (d n)) hb0 hbq
  rw [hre]
  simp only [afghDecrypt₁Encoded, BBS.bbsDecryptEncoded, hskB, ofBits_encNat,
    undelimit_encProd_bits, dropDelimited_encProd_bits, encBits_apply, smul_gt, hinv, groupSub_gt]
  exact congrArg (P.GT.encode (d n)) (BBS.dec_enc (P.GT.generator (d n)) m hbne r)

/-- **Word-level `AFGH` level-2 decryption correctness**. -/
theorem afghDecrypt₂Encoded_afghEncrypt₂Encoded (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc)
    (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (m : P.GT.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncrypt₂Encoded P d n keys.1 (P.GT.encode (d n) m))).support) :
    afghDecrypt₂Encoded P d n keys.2 ct = P.GT.encode (d n) m := by
  obtain ⟨a, ha0, haq, hpk, hsk⟩ := BBS.bbsKeyGen_spec d n hkeys
  rw [hpk] at hct
  obtain ⟨r, _, rfl⟩ := (mem_support_afghEncrypt₂Encoded_iff d n a m ct).mp hct
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  let q := P.G₀.order (d n)
  have hane : (a : ZMod q) ≠ 0 := natCast_ne_zero_of_pos_lt ha0 haq
  have hinv := natCast_modInv_eq_inv (P.G₀.prime_order (d n)) ha0 haq
  simp only [afghDecrypt₂Encoded, hsk, ofBits_encNat, undelimit_encProd_bits,
    dropDelimited_encProd_bits, encBits_apply, smul_smul]
  have hp := pairEncoded_smul_smul_self P hsym (d n) ((r : ZMod q) * (a : ZMod q)) 1
  rw [one_smul] at hp
  rw [hp]
  have hk : (a : ZMod q)⁻¹ * ((r : ZMod q) * (a : ZMod q) * 1) = (r : ZMod q) := by
    calc (a : ZMod q)⁻¹ * ((r : ZMod q) * (a : ZMod q) * 1)
        = (a : ZMod q)⁻¹ * (a : ZMod q) * (r : ZMod q) := by ring
      _ = (r : ZMod q) := by rw [inv_mul_cancel₀ hane, one_mul]
  simp only [smul_gt, smul_smul, hinv, hk, groupSub_gt]
  exact congrArg (P.GT.encode (d n)) (add_sub_cancel_right m _)

/-- Collusion recovery: combining `keysB.2` and `afghReKeyGen keysA.2 keysB.2` recovers `a⁻¹ • g₀`,
which decrypts level-2 ciphertexts of `keysA` via `afghDecrypt₂WeakEncoded`. -/
theorem afghDecrypt₂WeakEncoded_afghColludeWeakKey_afghEncrypt₂Encoded (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (n : ℕ) {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (hB : keysB ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (m : P.GT.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncrypt₂Encoded P d n keysA.1 (P.GT.encode (d n) m))).support) :
    afghDecrypt₂WeakEncoded P d n
        (afghColludeWeakKey P d n keysB.2 (afghReKeyGen P d n keysA.2 keysB.2)) ct =
      P.GT.encode (d n) m := by
  obtain ⟨a, ha0, haq, hpkA, hskA⟩ := BBS.bbsKeyGen_spec d n hA
  obtain ⟨b, hb0, hbq, _, hskB⟩ := BBS.bbsKeyGen_spec d n hB
  rw [hpkA] at hct
  obtain ⟨r, _, rfl⟩ := (mem_support_afghEncrypt₂Encoded_iff d n a m ct).mp hct
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  let q := P.G₀.order (d n)
  have hane : (a : ZMod q) ≠ 0 := natCast_ne_zero_of_pos_lt ha0 haq
  have hbne : (b : ZMod q) ≠ 0 := natCast_ne_zero_of_pos_lt hb0 hbq
  have hinvA := natCast_modInv_eq_inv (P.G₀.prime_order (d n)) ha0 haq
  have hinvB := natCast_modInv_eq_inv (P.G₀.prime_order (d n)) hb0 hbq
  simp only [afghDecrypt₂WeakEncoded, afghColludeWeakKey, afghReKeyGen, hskA, hskB, ofBits_encNat,
    undelimit_encProd_bits, dropDelimited_encProd_bits, encBits_apply, P.G₀.smul_encode, smul_smul]
  rw [pairEncoded_smul_smul_self P hsym]
  simp only [groupSub_gt, hinvB]
  have hk : ((r : ZMod q) * (a : ZMod q)) *
      ((b : ZMod q)⁻¹ * (((BinaryGcd.modInv a q * b) % q : ℕ) : ZMod q)) = (r : ZMod q) := by
    push_cast [ZMod.natCast_mod]
    rw [hinvA]
    calc (r : ZMod q) * (a : ZMod q) * ((b : ZMod q)⁻¹ * ((a : ZMod q)⁻¹ * (b : ZMod q)))
        = ((a : ZMod q) * (a : ZMod q)⁻¹) * ((b : ZMod q) * (b : ZMod q)⁻¹) * (r : ZMod q) := by
          ring
      _ = (r : ZMod q) := by rw [mul_inv_cancel₀ hane, mul_inv_cancel₀ hbne, one_mul, one_mul]
  rw [hk, add_sub_cancel_right]

/-- Single-bit `AFGH` level-1 decryption correctness. -/
theorem afghDecryptBit₁_afghEncryptBit₁ (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (b : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncryptBit₁ P d n keys.1 b)).support) :
    afghDecryptBit₁ P d n keys.2 ct = b := by
  have hm := afghDecrypt₁Encoded_afghEncrypt₁Encoded hsym d n hkeys
    (if b then P.GT.generator (d n) else 0)
    (by cases b <;> simpa [afghEncryptBit₁, encodeGroupBit] using hct)
  simp only [afghDecryptBit₁, BBS.bbsDecryptBit, hm]
  cases b <;> simp [(P.GT.encode_injective (d n)).eq_iff, P.GT.generator_ne_zero (d n)]

/-- Single-bit `AFGH` level-2 decryption correctness. -/
theorem afghDecryptBit₂_afghEncryptBit₂ (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (b : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncryptBit₂ P d n keys.1 b)).support) :
    afghDecryptBit₂ P d n keys.2 ct = b := by
  have hm := afghDecrypt₂Encoded_afghEncrypt₂Encoded hsym d n hkeys
    (if b then P.GT.generator (d n) else 0)
    (by cases b <;> simpa [afghEncryptBit₂, encodeGroupBit] using hct)
  simp only [afghDecryptBit₂, hm]
  cases b <;> simp [(P.GT.encode_injective (d n)).eq_iff, P.GT.generator_ne_zero (d n)]

/-- Single-bit `AFGH` level-1 decryption recovers re-encrypted level-2 bit ciphertexts. -/
theorem afghDecryptBit₁_afghReEncrypt_afghEncryptBit₂ (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (n : ℕ) {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (hB : keysB ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (b : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncryptBit₂ P d n keysA.1 b)).support) :
    afghDecryptBit₁ P d n keysB.2
        (afghReEncrypt P d n (afghReKeyGen P d n keysA.2 keysB.2) ct) = b := by
  have hm := afghDecrypt₁Encoded_afghReEncrypt_afghEncrypt₂Encoded hsym d n hA hB
    (if b then P.GT.generator (d n) else 0)
    (by cases b <;> simpa [afghEncryptBit₂, encodeGroupBit] using hct)
  simp only [afghDecryptBit₁, BBS.bbsDecryptBit, hm]
  cases b <;> simp [(P.GT.encode_injective (d n)).eq_iff, P.GT.generator_ne_zero (d n)]

/-- Multi-bit `AFGH` level-1 decryption correctness. -/
theorem afghWordDecrypt₁_afghWordEncrypt₁ (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghWordEncrypt₁ P d n keys.1 bits)).support) :
    afghWordDecrypt₁ P d n keys.2 ct = bits :=
  bitwiseDecrypt_bitwiseEncrypt (fun b _ h => afghDecryptBit₁_afghEncryptBit₁ hsym d n hkeys b h)
    bits hct

/-- Multi-bit `AFGH` level-2 decryption correctness. -/
theorem afghWordDecrypt₂_afghWordEncrypt₂ (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghWordEncrypt₂ P d n keys.1 bits)).support) :
    afghWordDecrypt₂ P d n keys.2 ct = bits :=
  bitwiseDecrypt_bitwiseEncrypt (fun b _ h => afghDecryptBit₂_afghEncryptBit₂ hsym d n hkeys b h)
    bits hct

/-- Multi-bit `AFGH` re-encryption correctness from level-2 `keysA` to level-1 `keysB`. -/
theorem afghWordDecrypt₁_afghWordReEncrypt_afghWordEncrypt₂ (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (n : ℕ) {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (hB : keysB ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghWordEncrypt₂ P d n keysA.1 bits)).support) :
    afghWordDecrypt₁ P d n keysB.2
        (afghWordReEncrypt P d n (afghReKeyGen P d n keysA.2 keysB.2) ct) = bits :=
  bitwiseDecrypt_bitwiseReEncrypt_bitwiseEncrypt
    (fun b _ h => afghDecryptBit₁_afghReEncrypt_afghEncryptBit₂ hsym d n hA hB b h) bits hct

end AFGH

end Cslib.Crypto.ProxyReEncryption
