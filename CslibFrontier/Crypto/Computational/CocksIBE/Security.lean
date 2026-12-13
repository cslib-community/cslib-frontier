/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Crypto.Computational.CocksIBE.Sampling
public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
public import CslibFrontier.Crypto.Computational.GoldwasserMicali
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Jacobi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Probabilistic Cocks IBE: Key Extraction, Decryption Error, and IND-CPA Security

Formalizes the probabilistic key generation, private-key extraction, word-level encryption,
negligible decryption-error bound, and uniform strict-PPT IND-CPA / multi-bit WordINDCPA security
reduction to `QuadraticResiduosityHard` for Clifford Cocks' quadratic-residuosity identity-based
encryption scheme (*An Identity Based Encryption Scheme Based on Quadratic Residues*, IMA
International Conference on Cryptography and Coding, 2001):

* **Keys and PKG extraction (`encSecretKey`, `publicKey`, `secretKey`, `masterKeyGen`,
  `extractKeyNat`, `extractKey`, `keyGen`)**: `masterKeyGen gen` outputs the master public key
  `encNat (d.p * d.q)` and master secret key `(d.p, d.q)`; `extractKey` extracts the principal
  Blum square-root receiver key `(usePos, r)` for any identity residue `a ∈ jacobiPosSet d.p d.q`
  in deterministic polynomial time (`computableInPolyTime_extractKey`, `extractKeyNat_correct`).
  For the challenge-identity chosen-plaintext security game (`Encryption.INDCPA`), `keyGen gen`
  draws `d ← gen n`, a fair sign bit `usePos`, and `rRaw ← ProbComp.sampleModNat (n + |N|) N`,
  publishing `pk = ⟨N, ±r^2 mod N⟩` and keeping `sk = ⟨N, (usePos, r)⟩`. Its public-key marginal
  is within `5 / 2 ^ n` statistical distance of `idealPublicKeyLaw` (uniform `a ∈ J_N^{+1}`)
  whenever `d` is an `n`-bit Blum modulus (`closeTo_keyGen_idealPublicKeyLaw`).
* **Encryption and decryption (`encryptBitNat`, `encryptPairNat`, `encrypt`, `decrypt`,
  `encryptWord`, `decryptWord`)**: `encrypt n pk m` samples two independent masks
  `t₁, t₂ ← sampleJacobiSign m n N` and forms `(t₁ + a * t₁⁻¹ mod N, t₂ - a * t₂⁻¹ mod N)`. Both
  1-bit encryption and bitwise multi-bit encryption (`encryptWord`) are certified uniform strict
  PPT (`isPPTOn_encrypt`, `isPPTOn_encryptWord`), while `decrypt` and `decryptWord` are
  computable in deterministic polynomial time.
* **CRT-boundary decryption-error analysis (`toOuterMeasure_decrypt_encrypt_ne_le`,
  `toOuterMeasure_decrypt_encrypt_keyGen_ne_le`,
  `toOuterMeasure_decrypt_extractKey_encrypt_ne_le`,
  `toOuterMeasure_decryptWord_encryptWord_ne_le`)**: outside the `1 / 2 ^ n` rejection-sampling
  tail and the at most `(d.p - 1) + (d.q - 1)` units violating `IsUnit (1 + r * t⁻¹)`
  (`card_nonunit_one_add_mul_inv_le`, fraction `≤ 8 / 2 ^ n` in `jacobiSignSet d.p d.q m`),
  decryption succeeds deterministically by `CocksIBE.jacobiSym_encryptBit_add`, bounding
  per-bit decryption failure by `9 / 2 ^ n`.
* **Security reduction from `QuadraticResiduosityHard` (`qrDistinguisher`,
  `advantage_game_le_qr`, `indcpa_cocksIBE`, `wordINDCPA_cocksIBE`)**: given a QR challenge
  `(N, y)`, `qrDistinguisher` flips a random branch `usePos`, sets `pk = ⟨N, if usePos then y
  else -y⟩`, places the adversary's challenge bit `m_bit` in the `y`-branch and a dummy `false`
  in the `(-y)`-branch, and returns `guess ^^ bit`. For `y ∈ QR_N`, `-y ∈ QNR_N^{+1}` hides
  the dummy branch identically (`idealEncryptBit_eq_of_mem_positiveNonresidues`), matching the
  ideal challenge-identity game; for `y ∈ QNR_N^{+1}`, the `y`-branch hides `m_bit` identically.
  This yields the concrete bound `Encryption.advantage ≤ 2 * QR_adv + 15 / 2 ^ n` and asymptotic
  `Encryption.INDCPA` and `Encryption.WordINDCPA` from `QuadraticResiduosityHard` alone.

## References

* Clifford Cocks, *An Identity Based Encryption Scheme Based on Quadratic Residues*,
  IMA International Conference on Cryptography and Coding, 2001.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 15.4
  (Quadratic residuosity assumption).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 11.2
  (Attack Game 11.1 and Definition 11.2 for chosen-plaintext security).
-/

public section

namespace Cslib.Crypto.CocksIBE

open Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

private instance (d : ModulusDesc) : NeZero (d.p * d.q) :=
  ⟨Nat.mul_ne_zero d.prime_p.ne_zero d.prime_q.ne_zero⟩

private instance (d : ModulusDesc) : Fact (1 < d.p * d.q) :=
  ⟨d.one_lt_mul⟩

private theorem val_neg_ne_zero (d : ModulusDesc) {a : ZMod (d.p * d.q)} (ha : a ≠ 0) :
    (-a).val = (d.p * d.q - a.val % (d.p * d.q)) % (d.p * d.q) := by
  have hlt₁ : a.val < d.p * d.q := a.val_lt
  have hlt₂ : (-a).val < d.p * d.q := (-a).val_lt
  have hpos₁ : 0 < a.val := Nat.pos_of_ne_zero fun h => ha ((ZMod.val_eq_zero _).mp h)
  have hpos₂ : 0 < (-a).val := Nat.pos_of_ne_zero fun h =>
    ha (neg_eq_zero.mp ((ZMod.val_eq_zero _).mp h))
  have hsum : ((-a).val + a.val) % (d.p * d.q) = 0 := by
    rw [← ZMod.val_add, neg_add_cancel, ZMod.val_zero]
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have hk1 : k = 1 := by nlinarith
  subst hk1
  rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem val_neg_unit (d : ModulusDesc) (u : (ZMod (d.p * d.q))ˣ) :
    (-u.val).val = (d.p * d.q - u.val.val % (d.p * d.q)) % (d.p * d.q) :=
  val_neg_ne_zero d u.ne_zero

attribute [local fun_prop] computableInPolyTime_powMod
  GoldwasserMicali.computableInPolyTime_isQuadResidueNat
  computableInPolyTime_unitOrOne isPPTOn_sampleModNat isPPTOn_sampleJacobiSign

@[local fun_prop]
private theorem computableInPolyTime_modulusDesc_p :
    ComputableInPolyTime ModulusDesc.p encModulusDesc encNat :=
  (ComputableInPolyTime.of_eq (f := ModulusDesc.toPair) (encIn := encModulusDesc)
    (encOut := encProd encNat encNat) fun _ => rfl).fst'

@[local fun_prop]
private theorem computableInPolyTime_modulusDesc_q :
    ComputableInPolyTime ModulusDesc.q encModulusDesc encNat :=
  (ComputableInPolyTime.of_eq (f := ModulusDesc.toPair) (encIn := encModulusDesc)
    (encOut := encProd encNat encNat) fun _ => rfl).snd'

/-! ### Key encodings, master setup, PKG extraction, and challenge-identity keygen -/

/-- Encoding of a Cocks identity secret key `(N, (usePos, r))`: modulus `N`, branch-sign bit
`usePos`, and modular square root `r` of `if usePos then a else -a`. -/
abbrev encSecretKey : ℕ × Bool × ℕ ↪ List Bool :=
  encProd encNat (encProd encBool encNat)

/-- Encoded Cocks challenge-identity public key `⟨N, a⟩`. -/
@[expose] def publicKey (N a : ℕ) : List Bool :=
  encProd encNat encNat (N, a)

/-- Encoded Cocks identity secret key `⟨N, (usePos, r)⟩`. -/
@[expose] def secretKey (N : ℕ) (usePos : Bool) (r : ℕ) : List Bool :=
  encSecretKey (N, usePos, r)

/-- Master key-generation algorithm for the PKG: draw `d ← gen n` and output master public key
`encNat (d.p * d.q)` together with master secret key `encProd encNat encNat (d.p, d.q)`. -/
@[expose] noncomputable def masterKeyGen (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d ← gen n
  return (encNat (d.p * d.q), encProd encNat encNat (d.p, d.q))

/-- Arithmetic PKG key extraction for Blum primes `(p, q)` and residue `a` (`J_{p*q}(a) = 1`):
return `(true, r)` with `r = blumSqrt(a)` when `isQuadResidueNat p q a = true`, and
`(false, r)` with `r = blumSqrt(-a mod (p * q))` otherwise. -/
@[expose] def extractKeyNat (p q a : ℕ) : Bool × ℕ :=
  let N := p * q
  let e := ((p - 1) * (q - 1) + 4) / 8
  if GoldwasserMicali.isQuadResidueNat p q a then (true, powMod N a e)
  else (false, powMod N (N - a % N) e)

/-- Word-level PKG key extraction mapping `(msk, a)` to `secretKey (p * q) res.1 res.2`. -/
@[expose] def extractKey (msk : List Bool) (a : ℕ) : List Bool :=
  let p := ofBits (undelimit msk)
  let q := ofBits (dropDelimited msk)
  let res := extractKeyNat p q a
  secretKey (p * q) res.1 res.2

/-- `masterKeyGen gen` is uniformly strict PPT whenever `gen` is. -/
theorem isPPTOn_masterKeyGen {gen : ℕ → ProbComp ModulusDesc}
    (hgen : IsPPTOn encUnary encModulusDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (masterKeyGen gen) := by
  realize_ppt [masterKeyGen]

/-- `extractKeyNat` is computable in polynomial time on binary naturals `(p, q, a)`. -/
theorem computableInPolyTime_extractKeyNat {α : Type} {input : α ↪ List Bool}
    {p q a : α → ℕ}
    (hp : ComputableInPolyTime p input encNat)
    (hq : ComputableInPolyTime q input encNat)
    (ha : ComputableInPolyTime a input encNat) :
    ComputableInPolyTime (fun x => extractKeyNat (p x) (q x) (a x)) input
      (encProd encBool encNat) := by
  realize_ppt [extractKeyNat]

attribute [local fun_prop] computableInPolyTime_extractKeyNat

/-- `extractKey` is computable in polynomial time on `(msk, a)`. -/
theorem computableInPolyTime_extractKey :
    ComputableInPolyTime (fun x : List Bool × ℕ => extractKey x.1 x.2)
      (encProd encBits encNat) encBits := by
  realize_ppt [extractKey, secretKey, encSecretKey]

/-- For a Blum modulus `d` and any `a ∈ jacobiPosSet d.p d.q`, `extractKeyNat d.p d.q a.val.val`
returns `(usePos, r)` matching the principal square root `rUnit` of `if usePos then a else -a`. -/
theorem extractKeyNat_correct (d : ModulusDesc) (hblum : IsBlumModulus d.p d.q)
    {a : (ZMod (d.p * d.q))ˣ} (ha : a ∈ jacobiPosSet d.p d.q) :
    let res := extractKeyNat d.p d.q a.val.val
    let rUnit : (ZMod (d.p * d.q))ˣ :=
      if res.1 then blumSqrt d.p d.q a else blumSqrt d.p d.q (-a)
    res.2 = rUnit.val.val ∧ rUnit ^ 2 = if res.1 then a else -a := by
  have hN0 : d.p * d.q ≠ 0 := NeZero.ne (d.p * d.q)
  have hposN : 0 < d.p * d.q := Nat.pos_of_ne_zero hN0
  have heq_qr := GoldwasserMicali.isQuadResidueNat_unit_eq d a
  have hpow (u : (ZMod (d.p * d.q))ˣ) :
      powMod (d.p * d.q) u.val.val (((d.p - 1) * (d.q - 1) + 4) / 8) =
        (blumSqrt d.p d.q u).val.val := by
    rw [powMod_of_ne_zero hN0, blumSqrt,
      ← ZMod.val_natCast_of_lt (a := u.val.val ^ _ % _) (Nat.mod_lt _ hposN)]
    congr 1
    rw [ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]
  by_cases hqr : a ∈ quadResidueSet d.p d.q
  · have hsq : IsSquare a := (Finset.mem_filter.mp hqr).2
    have htest : GoldwasserMicali.isQuadResidueNat d.p d.q a.val.val = true := by
      rw [heq_qr]; exact decide_eq_true hsq
    have hbs := blumSqrt_sq d.p d.q hblum hqr
    dsimp only [extractKeyNat]
    simp only [htest, ↓reduceIte, hpow a, hbs.1, and_self]
  · have hnsq : ¬ IsSquare a := fun h => hqr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have htest : GoldwasserMicali.isQuadResidueNat d.p d.q a.val.val = false := by
      rw [heq_qr]; exact decide_eq_false hnsq
    have ha_nr : a ∈ positiveNonresidues d.p d.q := by
      have hu := Finset.mem_union.mp ((jacobiPosSet_eq_disjoint_union d.p d.q).1 ▸ ha)
      exact hu.resolve_left hqr
    have hneg_qr := neg_mem_quadResidueSet_of_mem_positiveNonresidues d hblum ha_nr
    have hbs := blumSqrt_sq d.p d.q hblum hneg_qr
    have hval_neg : d.p * d.q - a.val.val % (d.p * d.q) = (-a).val.val := by
      have hne0 : a.val.val ≠ 0 := fun h0 => a.ne_zero ((ZMod.val_eq_zero _).mp h0)
      rw [Units.val_neg, val_neg_unit d a, Nat.mod_eq_of_lt a.val.val_lt,
        Nat.mod_eq_of_lt (by omega)]
    dsimp only [extractKeyNat]
    simp only [htest, Bool.false_eq_true, ↓reduceIte, hval_neg, hpow (-a), hbs.1, and_self]

/-- Challenge-identity Cocks key generation: draw `d ← gen n`, a fair branch bit `usePos`, and
`rRaw ← ProbComp.sampleModNat (n + |N|) N` (`r := unitOrOne N rRaw`), set
`a := if usePos then r ^ 2 % N else (N - r ^ 2 % N) % N`, and return `(publicKey N a,
secretKey N usePos r)`. -/
@[expose] noncomputable def keyGen (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d ← gen n
  let usePos ← ProbComp.uniform Bool
  let N := d.p * d.q
  let rRaw ← ProbComp.sampleModNat (n + (encNat N).length) N
  let r := unitOrOne N rRaw
  let sq := r * r % N
  let a := if usePos then sq else (N - sq) % N
  return (publicKey N a, secretKey N usePos r)

/-- `keyGen gen` is uniformly strict PPT whenever the modulus sampler `gen` is. -/
theorem isPPTOn_keyGen {gen : ℕ → ProbComp ModulusDesc}
    (hgen : IsPPTOn encUnary encModulusDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen gen) := by
  realize_ppt [keyGen, publicKey, secretKey, encSecretKey]

/-- Ideal public-key marginal of Cocks IBE: draw `d ← setup n` and a uniform challenge identity
`a ← jacobiPosSet d.p d.q`, returning `publicKey (d.p * d.q) a.val.val`. -/
@[expose] noncomputable def idealPublicKeyLaw (setup : ℕ → PMF ModulusDesc) (n : ℕ) :
    PMF (List Bool) := do
  let d ← setup n
  let a ← PMF.uniformOfFintype (jacobiPosSet d.p d.q)
  pure (publicKey (d.p * d.q) a.val.val.val)

private theorem signedSq_nat_eq (d : ModulusDesc) (usePos : Bool) (u : (ZMod (d.p * d.q))ˣ) :
    (let N := d.p * d.q
     let sq := u.val.val * u.val.val % N
     if usePos then sq else (N - sq) % N) =
      (if usePos then u ^ 2 else -(u ^ 2) : (ZMod (d.p * d.q))ˣ).val.val := by
  dsimp only
  have hsq : u.val.val * u.val.val % (d.p * d.q) = (u ^ 2).val.val := by
    rw [pow_two, Units.val_mul, ZMod.val_mul]
  rw [hsq]
  cases usePos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Units.val_neg, val_neg_unit d (u ^ 2), Nat.mod_eq_of_lt (u ^ 2).val.val_lt]
  · rfl

private theorem closeTo_keyGen_perModulus (d : ModulusDesc) (hblum : IsBlumModulus d.p d.q)
    (n : ℕ) (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) :
    CloseTo
      ((ProbComp.eval (ProbComp.uniform Bool)).bind fun usePos =>
        (ProbComp.eval (ProbComp.sampleModNat (n + (encNat (d.p * d.q)).length)
          (d.p * d.q))).map fun rRaw =>
          let r := unitOrOne (d.p * d.q) rRaw
          let sq := r * r % (d.p * d.q)
          publicKey (d.p * d.q) (if usePos then sq else (d.p * d.q - sq) % (d.p * d.q)))
      ((PMF.uniformOfFintype (jacobiPosSet d.p d.q)).map fun a =>
        publicKey (d.p * d.q) a.val.val.val)
      ((5 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let post (usePos : Bool) (r : ℕ) : List Bool :=
    let sq := r * r % (d.p * d.q)
    publicKey (d.p * d.q) (if usePos then sq else (d.p * d.q - sq) % (d.p * d.q))
  have hleft :
      ((ProbComp.eval (ProbComp.uniform Bool)).bind fun usePos =>
        (ProbComp.eval (ProbComp.sampleModNat (n + (encNat (d.p * d.q)).length)
          (d.p * d.q))).map (fun rRaw => post usePos (unitOrOne (d.p * d.q) rRaw))) =
      ((PMF.uniformOfFintype Bool).bind fun usePos =>
        ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat (d.p * d.q)).length)
          (d.p * d.q))).map (unitOrOne (d.p * d.q))).map (post usePos)) := by
    rw [ProbComp.eval_uniform]
    congr 1; funext usePos
    rw [PMF.map_comp]
    rfl
  have hright :
      ((PMF.uniformOfFintype (jacobiPosSet d.p d.q)).map fun a =>
        publicKey (d.p * d.q) a.val.val.val) =
      ((PMF.uniformOfFintype Bool).bind fun usePos =>
        ((PMF.uniformOfFintype (ZMod (d.p * d.q))ˣ).map fun u => u.val.val).map
          (post usePos)) := by
    rw [← uniform_bool_signedSq_eq_jacobiPosSet d hblum, PMF.map_bind]
    congr 1; funext usePos
    rw [PMF.map_comp, PMF.map_comp]
    congr 1; funext u
    dsimp only [Function.comp_def, post]
    rw [signedSq_nat_eq d usePos u]
  rw [hleft, hright]
  refine CloseTo.bind_right (PMF.uniformOfFintype Bool) fun usePos _ => ?_
  exact (closeTo_sampleModNat_unitOrOne d n hsize).map (post usePos)

/-- Whenever `gen n` draws `n`-bit Blum moduli, the public-key marginal of `keyGen gen n` is
within `5 / 2 ^ n` statistical distance (`CloseTo`) of `idealPublicKeyLaw`. -/
theorem closeTo_keyGen_idealPublicKeyLaw {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size) :
    CloseTo ((ProbComp.eval (keyGen gen n)).map Prod.fst)
      (idealPublicKeyLaw (fun k => ProbComp.eval (gen k)) n)
      ((5 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hrew : (ProbComp.eval (keyGen gen n)).map Prod.fst =
      (ProbComp.eval (gen n)).bind fun d =>
        (ProbComp.eval (ProbComp.uniform Bool)).bind fun usePos =>
          (ProbComp.eval (ProbComp.sampleModNat (n + (encNat (d.p * d.q)).length)
            (d.p * d.q))).map fun rRaw =>
            let r := unitOrOne (d.p * d.q) rRaw
            let sq := r * r % (d.p * d.q)
            publicKey (d.p * d.q) (if usePos then sq else (d.p * d.q - sq) % (d.p * d.q)) := by
    simp only [keyGen, pmf_norm, PMF.map, Function.comp_def]
  have hid : idealPublicKeyLaw (fun k => ProbComp.eval (gen k)) n =
      (ProbComp.eval (gen n)).bind fun d =>
        (PMF.uniformOfFintype (jacobiPosSet d.p d.q)).map fun a =>
          publicKey (d.p * d.q) a.val.val.val := by
    unfold idealPublicKeyLaw
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rfl
  rw [hrew, hid]
  exact CloseTo.bind_right (ProbComp.eval (gen n)) fun d hd =>
    closeTo_keyGen_perModulus d (hblum d hd) n (hsize d hd)

/-! ### Encryption, decryption, and bitwise lifting -/

/-- Arithmetic single-branch Cocks encryption `(t + a * t⁻¹) mod N` using `BinaryGcd.modInv`. -/
@[expose] def encryptBitNat (N a t : ℕ) : ℕ :=
  (t + a * BinaryGcd.modInv t N) % N

/-- Arithmetic dual-branch Cocks ciphertext pair `(encryptBitNat N a t₁,
encryptBitNat N ((N - a % N) % N) t₂)`. -/
@[expose] def encryptPairNat (N a t₁ t₂ : ℕ) : ℕ × ℕ :=
  (encryptBitNat N a t₁, encryptBitNat N ((N - a % N) % N) t₂)

/-- Probabilistic Cocks 1-bit encryption under `pk = publicKey N a`: sample two independent masks
`t₁, t₂ ← sampleJacobiSign m n N`, guard with `unitOrOne N`, and encode `encryptPairNat`. -/
@[expose] noncomputable def encrypt (n : ℕ) (pk : List Bool) (m : Bool) : ProbComp (List Bool) := do
  let N := ofBits (undelimit pk)
  let a := ofBits (dropDelimited pk)
  let t₁ ← sampleJacobiSign m n N
  let t₂ ← sampleJacobiSign m n N
  let p := encryptPairNat N a (unitOrOne N t₁) (unitOrOne N t₂)
  return encProd encNat encNat p

/-- Deterministic Cocks 1-bit decryption under `sk = secretKey N usePos r`: select branch `c`
from `ct` using `usePos` and return `true` iff `jacobiSym ((c + 2 * r) % N : ℤ) N = -1`. -/
@[expose] def decrypt (sk ct : List Bool) : Bool :=
  let N := ofBits (undelimit sk)
  let rest := dropDelimited sk
  let usePos := (undelimit rest == [true])
  let r := ofBits (dropDelimited rest)
  let c := if usePos then ofBits (undelimit ct) else ofBits (dropDelimited ct)
  decide (jacobiSym (((c + 2 * r) % N : ℕ) : ℤ) N = -1)

/-- Bitwise multi-bit Cocks encryption (`Encryption.bitwiseEncrypt encrypt`). -/
@[expose] noncomputable def encryptWord (n : ℕ) (pk bits : List Bool) : ProbComp (List Bool) :=
  Encryption.bitwiseEncrypt encrypt n pk bits

/-- Bitwise multi-bit Cocks decryption (`Encryption.bitwiseDecrypt decrypt`). -/
@[expose] def decryptWord (sk ct : List Bool) : List Bool :=
  Encryption.bitwiseDecrypt decrypt sk ct

/-- `encryptBitNat` is computable in polynomial time on binary naturals. -/
theorem computableInPolyTime_encryptBitNat {α : Type} {input : α ↪ List Bool}
    {N a t : α → ℕ}
    (hN : ComputableInPolyTime N input encNat)
    (ha : ComputableInPolyTime a input encNat)
    (ht : ComputableInPolyTime t input encNat) :
    ComputableInPolyTime (fun x => encryptBitNat (N x) (a x) (t x)) input encNat := by
  realize_ppt [encryptBitNat]

attribute [local fun_prop] computableInPolyTime_encryptBitNat

/-- `encrypt` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPTOn_encrypt :
    IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m) := by
  realize_ppt [encrypt, encryptPairNat]

/-- `decrypt` is computable in polynomial time. -/
theorem computableInPolyTime_decrypt :
    ComputableInPolyTime (fun x : List Bool × List Bool => decrypt x.1 x.2)
      (encProd encBits encBits) encBool := by
  realize_ppt [decrypt]

/-- `encryptWord` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPTOn_encryptWord :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨n, pk, bits⟩ => encryptWord n pk bits) :=
  Encryption.isPPTOn_bitwiseEncrypt isPPTOn_encrypt

/-- `decryptWord` is computable in polynomial time. -/
theorem computableInPolyTime_decryptWord :
    ComputableInPolyTime (fun x : List Bool × List Bool => decryptWord x.1 x.2)
      (encProd encBits encBits) encBits :=
  Encryption.computableInPolyTime_bitwiseDecrypt computableInPolyTime_decrypt

/-! ### Ideal encryption closeness and CRT-boundary decryption-error analysis -/

/-- When `t : (ZMod (d.p * d.q))ˣ`, `encryptBitNat` computes `(encryptBit a t.val).val`. -/
theorem encryptBitNat_eq_encryptBit_val (d : ModulusDesc) (a : ZMod (d.p * d.q))
    (t : (ZMod (d.p * d.q))ˣ) :
    encryptBitNat (d.p * d.q) a.val t.val.val = (encryptBit a t).val := by
  have hpos : 0 < d.p * d.q := Nat.pos_of_ne_zero (NeZero.ne (d.p * d.q))
  have hinv : (BinaryGcd.modInv t.val.val (d.p * d.q) : ZMod (d.p * d.q)) =
      (t⁻¹ : (ZMod (d.p * d.q))ˣ) := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val hpos (ZMod.val_coe_unit_coprime t),
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.inv_eq_of_mul_eq_one (d.p * d.q) t.val ↑t⁻¹ (Units.mul_inv t)]
  rw [encryptBitNat, ← ZMod.val_natCast_of_lt (a := (t.val.val + _) % _) (Nat.mod_lt _ hpos)]
  congr 1
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, hinv,
    encryptBit]

private theorem closeTo_sampleJacobiSign_pair (d : ModulusDesc)
    (m₁ m₂ : Bool) (n : ℕ) (x₁ x₂ : ZMod (d.p * d.q)) :
    CloseTo
      ((ProbComp.eval (sampleJacobiSign m₁ n (d.p * d.q))).bind fun t₁ =>
        (ProbComp.eval (sampleJacobiSign m₂ n (d.p * d.q))).map fun t₂ =>
          (encryptBitNat (d.p * d.q) x₁.val (unitOrOne (d.p * d.q) t₁),
            encryptBitNat (d.p * d.q) x₂.val (unitOrOne (d.p * d.q) t₂)))
      ((idealEncryptBit d x₁ m₁).bind fun c₁ =>
        (idealEncryptBit d x₂ m₂).map fun c₂ => (c₁.val, c₂.val))
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hright :
      ((idealEncryptBit d x₁ m₁).bind fun c₁ =>
        (idealEncryptBit d x₂ m₂).map fun c₂ => (c₁.val, c₂.val)) =
      ((PMF.uniformOfFintype (jacobiSignSet d.p d.q m₁)).map fun u => u.val.val.val).bind fun t₁ =>
        ((PMF.uniformOfFintype (jacobiSignSet d.p d.q m₂)).map fun u => u.val.val.val).map
          fun t₂ => (encryptBitNat (d.p * d.q) x₁.val (unitOrOne (d.p * d.q) t₁),
            encryptBitNat (d.p * d.q) x₂.val (unitOrOne (d.p * d.q) t₂)) := by
    simp only [idealEncryptBit, pmf_norm]
    congr 1; funext u₁; congr 1; funext u₂
    rw [unitOrOne_val_coe_unit u₁.val, unitOrOne_val_coe_unit u₂.val,
      encryptBitNat_eq_encryptBit_val d x₁ u₁.val, encryptBitNat_eq_encryptBit_val d x₂ u₂.val]
  have hsum : ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) =
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_inj.mpr (NNReal.eq (by push_cast; ring))
  rw [hright, ← hsum]
  exact CloseTo.bind (closeTo_sampleJacobiSign d m₁ n) fun t₁ _ =>
    (closeTo_sampleJacobiSign d m₂ n).map _

/-- Replacing probabilistic `encrypt n (publicKey N a.val.val) m` by the ideal law
`idealEncryptPair d a.val m` changes distributions by at most `1 / 2 ^ n` in `CloseTo`. -/
theorem closeTo_encrypt_idealEncrypt (d : ModulusDesc) (a : (ZMod (d.p * d.q))ˣ)
    (m : Bool) (n : ℕ) :
    CloseTo (ProbComp.eval (encrypt n (publicKey (d.p * d.q) a.val.val) m))
      ((idealEncryptPair d a.val m).map fun p => encProd encNat encNat (p.1.val, p.2.val))
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hmap := (closeTo_sampleJacobiSign_pair d m m n a.val (-a.val)).map (encProd encNat encNat)
  have hleft :
      (((ProbComp.eval (sampleJacobiSign m n (d.p * d.q))).bind fun t₁ =>
        (ProbComp.eval (sampleJacobiSign m n (d.p * d.q))).map fun t₂ =>
          (encryptBitNat (d.p * d.q) a.val.val (unitOrOne (d.p * d.q) t₁),
            encryptBitNat (d.p * d.q) (-a.val).val (unitOrOne (d.p * d.q) t₂))).map
        (encProd encNat encNat)) =
      ProbComp.eval (encrypt n (publicKey (d.p * d.q) a.val.val) m) := by
    simp only [encrypt, encryptPairNat, publicKey, undelimit_encProd, dropDelimited_encProd,
      ofBits_encNat, ← val_neg_unit d a, pmf_norm, PMF.map, Function.comp_def]
  have hright :
      (((idealEncryptBit d a.val m).bind fun c₁ =>
        (idealEncryptBit d (-a.val) m).map fun c₂ => (c₁.val, c₂.val)).map
        (encProd encNat encNat)) =
      ((idealEncryptPair d a.val m).map fun p => encProd encNat encNat (p.1.val, p.2.val)) := by
    simp only [idealEncryptPair, pmf_norm, PMF.map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      Function.comp_def]
  rwa [hleft, hright] at hmap

private theorem decrypt_branch_of_unit (d : ModulusDesc) (usePos : Bool)
    {a r : ZMod (d.p * d.q)} (hr : r ^ 2 = if usePos then a else -a) (m : Bool)
    {t : (ZMod (d.p * d.q))ˣ} (ht : t ∈ jacobiSignSet d.p d.q m)
    (hunit : IsUnit (1 + r * (t⁻¹ : (ZMod (d.p * d.q))ˣ))) (other : ℕ) :
    decrypt (secretKey (d.p * d.q) usePos r.val)
      (encProd encNat encNat (if usePos then ((encryptBit a t).val, other)
        else (other, (encryptBit (-a) t).val))) = m := by
  have hpos : 0 < d.p * d.q := Nat.pos_of_ne_zero (NeZero.ne (d.p * d.q))
  have hdec : decrypt (secretKey (d.p * d.q) usePos r.val)
      (encProd encNat encNat (if usePos then ((encryptBit a t).val, other)
        else (other, (encryptBit (-a) t).val))) =
      decide (jacobiSym ((((if usePos then encryptBit a t else encryptBit (-a) t) +
        2 * r : ZMod (d.p * d.q)).val : ℕ) : ℤ) (d.p * d.q) = -1) := by
    have htf : ([true] == [true]) = true := rfl
    have hft : ([false] == [true]) = false := rfl
    simp only [decrypt, secretKey, encSecretKey]
    cases usePos <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, undelimit_encProd, dropDelimited_encProd,
          ofBits_encNat, encBool_apply, htf, hft]
        rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ hpos)]
        simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          ZMod.natCast_zmod_val]
  rw [hdec]
  cases usePos
  · simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢
    rw [jacobiSym_encryptBit_add hr hunit, (mem_jacobiSignSet_iff d.p d.q m t).mp ht]
    cases m <;> decide
  · simp only [↓reduceIte] at hr ⊢
    rw [jacobiSym_encryptBit_add hr hunit, (mem_jacobiSignSet_iff d.p d.q m t).mp ht]
    cases m <;> decide

/-- Exact decryption on the unit-guard branch (`IsUnit (1 + r * t⁻¹)`): `decrypt` recovers `m`
via `CocksIBE.jacobiSym_encryptBit_add`. -/
theorem decrypt_encryptPairNat_of_unit (d : ModulusDesc) (usePos : Bool)
    {a r : ZMod (d.p * d.q)} (hr : r ^ 2 = if usePos then a else -a) (m : Bool)
    {t₁ t₂ : (ZMod (d.p * d.q))ˣ}
    (ht₁ : t₁ ∈ jacobiSignSet d.p d.q m) (ht₂ : t₂ ∈ jacobiSignSet d.p d.q m)
    (hunit : IsUnit (1 + r * ((if usePos then t₁ else t₂)⁻¹ : (ZMod (d.p * d.q))ˣ))) :
    decrypt (secretKey (d.p * d.q) usePos r.val)
      (encProd encNat encNat (encryptPairNat (d.p * d.q) a.val t₁.val.val t₂.val.val)) = m := by
  have hnegA : (d.p * d.q - a.val % (d.p * d.q)) % (d.p * d.q) = (-a).val := by
    by_cases ha0 : a = 0
    · simp [ha0]
    · exact (val_neg_ne_zero d ha0).symm
  simp only [encryptPairNat, hnegA, encryptBitNat_eq_encryptBit_val]
  cases usePos
  · simpa only [Bool.false_eq_true, ↓reduceIte] using
      decrypt_branch_of_unit d false hr m ht₂ hunit (encryptBit a t₁).val
  · simpa only [↓reduceIte] using
      decrypt_branch_of_unit d true hr m ht₁ hunit (encryptBit (-a) t₂).val

private theorem unit_eq_neg_of_not_isUnit_one_add_mul_inv {p : ℕ} (hp : p.Prime)
    (a : ZMod p) (u : (ZMod p)ˣ) (h : ¬ IsUnit (1 + a * (u⁻¹ : (ZMod p)ˣ))) :
    (u : ZMod p) = -a := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isUnit_iff_ne_zero, not_not] at h
  have hmul := congrArg (· * (u : ZMod p)) h
  rw [add_mul, one_mul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
    zero_mul, add_eq_zero_iff_eq_neg'] at hmul
  exact neg_eq_iff_eq_neg.mp hmul.symm

/-- At most `(d.p - 1) + (d.q - 1)` units `t : (ZMod (d.p * d.q))ˣ` violate the Cocks decryption
unit guard `IsUnit (1 + r * t⁻¹)`. -/
theorem card_nonunit_one_add_mul_inv_le (d : ModulusDesc) (r : ZMod (d.p * d.q)) :
    (Finset.univ.filter fun t : (ZMod (d.p * d.q))ˣ =>
      ¬ IsUnit (1 + r * (t⁻¹ : (ZMod (d.p * d.q))ˣ))).card ≤ (d.p - 1) + (d.q - 1) := by
  classical
  have hcop : d.p.Coprime d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  let hc := ZMod.chineseRemainder hcop
  let e := ZMod.unitsChineseRemainder hcop
  let badP : Finset ((ZMod d.p)ˣ × (ZMod d.q)ˣ) :=
    Finset.univ.filter fun uv => ((uv.1 : ZMod d.p) = -(hc r).1)
  let badQ : Finset ((ZMod d.p)ˣ × (ZMod d.q)ˣ) :=
    Finset.univ.filter fun uv => ((uv.2 : ZMod d.q) = -(hc r).2)
  have hsub :
      Finset.image e (Finset.univ.filter fun t : (ZMod (d.p * d.q))ˣ =>
        ¬ IsUnit (1 + r * (t⁻¹ : (ZMod (d.p * d.q))ˣ))) ⊆ badP ∪ badQ := by
    intro uv huv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp huv
    have hnu : ¬ IsUnit (hc (1 + r * (t⁻¹ : (ZMod (d.p * d.q))ˣ))) := fun h =>
      (Finset.mem_filter.mp ht).2 <| by
        have h' : IsUnit (hc.symm (hc (1 + r * (t⁻¹ : (ZMod (d.p * d.q))ˣ)))) :=
          h.map hc.symm.toRingHom
        rwa [hc.symm_apply_apply] at h'
    rw [map_add, map_one, map_mul, Prod.isUnit_iff, not_and_or] at hnu
    simp only [Finset.mem_union, badP, badQ, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hnu with hnp | hnq
    · left
      rw [Prod.fst_add, Prod.fst_one, Prod.fst_mul,
        (ZMod.coe_unitsChineseRemainder_fst hcop t⁻¹).symm,
        show (e t⁻¹).1 = (e t).1⁻¹ from congrArg Prod.fst (map_inv e t)] at hnp
      exact unit_eq_neg_of_not_isUnit_one_add_mul_inv d.prime_p (hc r).1 (e t).1 hnp
    · right
      rw [Prod.snd_add, Prod.snd_one, Prod.snd_mul,
        (ZMod.coe_unitsChineseRemainder_snd hcop t⁻¹).symm,
        show (e t⁻¹).2 = (e t).2⁻¹ from congrArg Prod.snd (map_inv e t)] at hnq
      exact unit_eq_neg_of_not_isUnit_one_add_mul_inv d.prime_q (hc r).2 (e t).2 hnq
  have hbadP : badP.card ≤ d.q - 1 := by
    have hinj : Set.InjOn (Prod.snd : (ZMod d.p)ˣ × (ZMod d.q)ˣ → (ZMod d.q)ˣ) badP :=
      fun _ hx _ hy heq => Prod.ext
        (Units.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)) heq
    have hcP := Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) hinj
    rwa [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime d.prime_q] at hcP
  have hbadQ : badQ.card ≤ d.p - 1 := by
    have hinj : Set.InjOn (Prod.fst : (ZMod d.p)ˣ × (ZMod d.q)ˣ → (ZMod d.p)ˣ) badQ :=
      fun _ hx _ hy heq => Prod.ext heq
        (Units.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
    have hcQ := Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) hinj
    rwa [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime d.prime_p] at hcQ
  have he_inj : Function.Injective e := e.injective
  finset_card [hsub, hbadP, hbadQ, he_inj]

private theorem bad_jacobi_fraction_le (d : ModulusDesc) (n : ℕ) (m : Bool)
    (hn : 3 ≤ n) (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) :
    (((d.p - 1) + (d.q - 1) : ℕ) : ℝ≥0∞) / ((jacobiSignSet d.p d.q m).card : ℝ≥0∞) ≤
      ((8 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hprime_ge {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hs : n ≤ p.size) : 2 ^ (n - 1) ≤ p - 1 := by
    have hpow : 2 ^ (n - 1) ≤ p := Nat.lt_size.mp (by omega : n - 1 < p.size)
    have hne : 2 ^ (n - 1) ≠ p := fun heq => by
      have hdvd : 2 ∣ p := heq ▸ dvd_pow_self 2 (by omega)
      rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
    omega
  have hp1 := hprime_ge d.prime_p d.two_lt_p hsize.1
  have hq1 := hprime_ge d.prime_q d.two_lt_q hsize.2
  have hnat : ((d.p - 1) + (d.q - 1)) * 2 ^ n ≤ 8 * (jacobiSignSet d.p d.q m).card := by
    have hcard := two_mul_card_jacobiSignSet d m
    have hsplit : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have h1 := Nat.mul_le_mul_left (d.p - 1) hq1
    have h2 := (Nat.mul_le_mul_left (d.q - 1) hp1).trans_eq (Nat.mul_comm _ _)
    nlinarith
  have hposCard : 0 < (jacobiSignSet d.p d.q m).card :=
    let ⟨u⟩ := (inferInstance : Nonempty (jacobiSignSet d.p d.q m))
    Finset.card_pos.mpr ⟨u.val, u.property⟩
  rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_ofNat, ENNReal.coe_pow,
    ENNReal.coe_ofNat, ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hposCard.ne')
      (ENNReal.natCast_ne_top _), div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
  exact_mod_cast hnat

/-- Outside the degenerate `¬ IsUnit (1 + r * t⁻¹)` CRT boundary, ideal encryption fails
decryption with probability at most `8 / 2 ^ n` when `n ≤ d.p.size ∧ n ≤ d.q.size`. -/
theorem toOuterMeasure_decrypt_idealEncryptPair_ne_le (d : ModulusDesc) (usePos : Bool)
    {a r : ZMod (d.p * d.q)} (hr : r ^ 2 = if usePos then a else -a) (m : Bool) (n : ℕ)
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) :
    ((idealEncryptPair d a m).map fun p =>
      encProd encNat encNat (p.1.val, p.2.val)).toOuterMeasure
        {ct | decrypt (secretKey (d.p * d.q) usePos r.val) ct ≠ m} ≤
      ((8 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  classical
  by_cases hn : n ≤ 2
  · have h1 : (1 : ℝ≥0) ≤ 8 / 2 ^ n := by
      rw [one_le_div (by positivity)]
      calc (2 : ℝ≥0) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hn
        _ ≤ 8 := by norm_num
    exact (Probability.PMF.toOuterMeasure_le_one _ _).trans (by exact_mod_cast h1)
  · let bad : Set (jacobiSignSet d.p d.q m) :=
      {t | ¬ IsUnit (1 + r * (t.val⁻¹ : (ZMod (d.p * d.q))ˣ))}
    have hrew : ((idealEncryptPair d a m).map fun p =>
        encProd encNat encNat (p.1.val, p.2.val)) =
        (PMF.uniformOfFintype (jacobiSignSet d.p d.q m)).bind fun t =>
          (PMF.uniformOfFintype (jacobiSignSet d.p d.q m)).map fun s =>
            encProd encNat encNat (if usePos then ((encryptBit a t.val).val,
              (encryptBit (-a) s.val).val) else ((encryptBit a s.val).val,
              (encryptBit (-a) t.val).val)) := by
      simp only [idealEncryptPair, idealEncryptBit, pmf_norm]
      cases usePos
      · pmf_swap
      · rfl
    have hbad : (PMF.uniformOfFintype (jacobiSignSet d.p d.q m)).toOuterMeasure bad ≤
        (((d.p - 1) + (d.q - 1) : ℕ) : ℝ≥0∞) / ((jacobiSignSet d.p d.q m).card : ℝ≥0∞) := by
      rw [Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_coe, div_eq_mul_inv]
      gcongr
      exact (Finset.card_le_card_of_injOn Subtype.val
        (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
        Subtype.val_injective.injOn).trans (card_nonunit_one_add_mul_inv_le d r)
    rw [hrew]
    refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ bad _ 0 fun t _ ht => ?_).trans
      ((add_zero _).trans_le (hbad.trans (bad_jacobi_fraction_le d n m (by omega) hsize)))
    rw [nonpos_iff_eq_zero]
    refine Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun ct hct hmem => ?_
    rw [PMF.mem_support_map_iff] at hct
    obtain ⟨s, _, rfl⟩ := hct
    cases usePos <;>
      exact hmem (decrypt_branch_of_unit d _ hr m t.property (not_not.mp ht) _)

/-- Probabilistic Cocks 1-bit encryption fails decryption with probability at most `9 / 2 ^ n`
when `n ≤ d.p.size ∧ n ≤ d.q.size` and `r ^ 2 = if usePos then a else -a`. -/
theorem toOuterMeasure_decrypt_encrypt_ne_le (d : ModulusDesc) (usePos : Bool)
    {a : (ZMod (d.p * d.q))ˣ} {r : ZMod (d.p * d.q)}
    (hr : r ^ 2 = if usePos then (a : ZMod (d.p * d.q)) else -a) (m : Bool) (n : ℕ)
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) :
    (ProbComp.eval (encrypt n (publicKey (d.p * d.q) a.val.val) m)).toOuterMeasure
        {ct | decrypt (secretKey (d.p * d.q) usePos r.val) ct ≠ m} ≤
      ((9 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hclose := closeTo_encrypt_idealEncrypt d a m n
    {ct | decrypt (secretKey (d.p * d.q) usePos r.val) ct ≠ m}
  have hideal := toOuterMeasure_decrypt_idealEncryptPair_ne_le d usePos hr m n hsize
  have hadd : ((8 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((9 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]; congr 1; ring
  exact hclose.trans ((add_le_add hideal le_rfl).trans_eq hadd)

/-- Over any key pair `(pk, sk)` in the support of `keyGen gen n` arising from `n`-bit moduli,
`encrypt n pk m` fails decryption under `sk` with probability at most `9 / 2 ^ n`. -/
theorem toOuterMeasure_decrypt_encrypt_keyGen_ne_le {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support)
    (m : Bool) :
    (ProbComp.eval (encrypt n keys.1 m)).toOuterMeasure {ct | decrypt keys.2 ct ≠ m} ≤
      ((9 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  supp_cases hkeys [keyGen] with ⟨d, hd, usePos, rRaw, hrRaw, rfl⟩
  have hposN : 0 < d.p * d.q := Nat.pos_of_ne_zero (NeZero.ne (d.p * d.q))
  have hrLt : rRaw < d.p * d.q := by
    rw [ProbComp.eval_sampleModNat] at hrRaw
    simp only [PMF.mem_support_map_iff] at hrRaw
    obtain ⟨x, _, rfl⟩ := hrRaw
    exact Nat.mod_lt _ hposN
  have huLt : unitOrOne (d.p * d.q) rRaw < d.p * d.q := by
    unfold unitOrOne; split_ifs
    · exact hrLt
    · exact d.one_lt_mul
  let rUnit : (ZMod (d.p * d.q))ˣ :=
    ZMod.unitOfCoprime (unitOrOne (d.p * d.q) rRaw) (coprime_unitOrOne (d.p * d.q) rRaw)
  have hrVal : rUnit.val.val = unitOrOne (d.p * d.q) rRaw := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt huLt]
  let aUnit : (ZMod (d.p * d.q))ˣ := if usePos then rUnit ^ 2 else -(rUnit ^ 2)
  have haVal : aUnit.val.val =
      (if usePos then unitOrOne (d.p * d.q) rRaw * unitOrOne (d.p * d.q) rRaw % (d.p * d.q)
        else (d.p * d.q - unitOrOne (d.p * d.q) rRaw * unitOrOne (d.p * d.q) rRaw % (d.p * d.q)) %
          (d.p * d.q)) := by
    rw [← hrVal]; exact (signedSq_nat_eq d usePos rUnit).symm
  have hrSq : (rUnit : ZMod (d.p * d.q)) ^ 2 =
      if usePos then (aUnit : ZMod (d.p * d.q)) else -aUnit := by
    cases usePos <;> simp [aUnit]
  dsimp only
  rw [← haVal, ← hrVal]
  exact toOuterMeasure_decrypt_encrypt_ne_le d usePos hrSq m n (hsize d hd)

/-- PKG decryption error bound: for any `n`-bit Blum modulus `d` and any identity
`a ∈ jacobiPosSet d.p d.q`, encrypting under `(d.p * d.q, a)` and decrypting with the extracted
key `extractKey (encProd encNat encNat (d.p, d.q)) a.val.val` fails with probability at most
`9 / 2 ^ n`. -/
theorem toOuterMeasure_decrypt_extractKey_encrypt_ne_le (d : ModulusDesc)
    (hblum : IsBlumModulus d.p d.q) (n : ℕ) (hsize : n ≤ d.p.size ∧ n ≤ d.q.size)
    {a : (ZMod (d.p * d.q))ˣ} (ha : a ∈ jacobiPosSet d.p d.q) (m : Bool) :
    (ProbComp.eval (encrypt n (publicKey (d.p * d.q) a.val.val) m)).toOuterMeasure
        {ct | decrypt (extractKey (encProd encNat encNat (d.p, d.q)) a.val.val) ct ≠ m} ≤
      ((9 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨hrVal, hrSq⟩ := extractKeyNat_correct d hblum ha
  have hex : extractKey (encProd encNat encNat (d.p, d.q)) a.val.val =
      secretKey (d.p * d.q) (extractKeyNat d.p d.q a.val.val).1
        (if (extractKeyNat d.p d.q a.val.val).1 then blumSqrt d.p d.q a
          else blumSqrt d.p d.q (-a)).val.val := by
    simp only [extractKey, undelimit_encProd, dropDelimited_encProd, ofBits_encNat]
    rw [hrVal]
  have hrSq' :
      ((if (extractKeyNat d.p d.q a.val.val).1 then blumSqrt d.p d.q a
          else blumSqrt d.p d.q (-a) : (ZMod (d.p * d.q))ˣ) : ZMod (d.p * d.q)) ^ 2 =
        if (extractKeyNat d.p d.q a.val.val).1 then (a : ZMod (d.p * d.q)) else -a := by
    have hval := congrArg Units.val hrSq
    cases h : (extractKeyNat d.p d.q a.val.val).1 <;>
      simp only [h, ↓reduceIte, Bool.false_eq_true, Units.val_pow_eq_pow_val,
        Units.val_neg] at hval ⊢
    · exact hval
    · exact hval
  rw [hex]
  exact toOuterMeasure_decrypt_encrypt_ne_le d _ hrSq' m n hsize

private theorem toOuterMeasure_decryptBits_mapM_ne_le {n : ℕ} {pk sk : List Bool}
    {ε : ℝ≥0∞} (herr : ∀ b : Bool,
      (ProbComp.eval (encrypt n pk b)).toOuterMeasure {ct | decrypt sk ct ≠ b} ≤ ε)
    (bits : List Bool) :
    (ProbComp.eval (bits.mapM (encrypt n pk))).toOuterMeasure
        {cts | cts.map (decrypt sk) ≠ bits} ≤ (bits.length : ℝ≥0∞) * ε := by
  induction bits with
  | nil =>
    have h0 : (ProbComp.eval (([] : List Bool).mapM (encrypt n pk))).toOuterMeasure
        {cts | cts.map (decrypt sk) ≠ []} = 0 := by
      rw [List.mapM_nil, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply]
      simp only [Set.mem_ofPred_eq, List.map_nil, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [h0]; exact zero_le
  | cons b bs ih =>
    have hrew : ProbComp.eval ((b :: bs).mapM (encrypt n pk)) =
        (ProbComp.eval (encrypt n pk b)).bind fun c₀ =>
          (ProbComp.eval (bs.mapM (encrypt n pk))).map (c₀ :: ·) := by
      simp only [List.mapM_cons, pmf_norm, PMF.map, Function.comp_def]
    rw [hrew]
    refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ {c₀ | decrypt sk c₀ ≠ b}
      {cts : List (List Bool) | cts.map (decrypt sk) ≠ b :: bs} ((bs.length : ℝ≥0∞) * ε)
      fun c₀ _ hc₀ => ?_).trans ?_
    · have hdec : decrypt sk c₀ = b := not_not.mp hc₀
      rw [PMF.toOuterMeasure_map_apply]
      have hset : (c₀ :: ·) ⁻¹' {cts | List.map (decrypt sk) cts ≠ b :: bs} =
          {rest | rest.map (decrypt sk) ≠ bs} := by
        ext rest
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.map_cons, hdec, ne_eq,
          List.cons.injEq, true_and]
      rw [hset]
      exact ih
    · refine (add_le_add (herr b) le_rfl).trans_eq ?_
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Multi-bit decryption error bound: given a per-bit decryption failure bound `ε` under `(pk, sk)`,
encrypting `bits` with `encryptWord n pk bits` and decrypting with `decryptWord sk` fails with
probability at most `bits.length * ε`. -/
theorem toOuterMeasure_decryptWord_encryptWord_ne_le {n : ℕ} {pk sk : List Bool}
    {ε : ℝ≥0∞} (herr : ∀ b : Bool,
      (ProbComp.eval (encrypt n pk b)).toOuterMeasure {ct | decrypt sk ct ≠ b} ≤ ε)
    (bits : List Bool) :
    (ProbComp.eval (encryptWord n pk bits)).toOuterMeasure {ct | decryptWord sk ct ≠ bits} ≤
      (bits.length : ℝ≥0∞) * ε := by
  have hrew : ProbComp.eval (encryptWord n pk bits) =
      (ProbComp.eval (bits.mapM (encrypt n pk))).map (encList encBits) := by
    simp only [encryptWord, Encryption.bitwiseEncrypt, ProbComp.eval_map]
  rw [hrew, PMF.toOuterMeasure_map_apply]
  have hset : encList encBits ⁻¹' {ct | decryptWord sk ct ≠ bits} =
      {cts | cts.map (decrypt sk) ≠ bits} := by
    ext cts
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, decryptWord, Encryption.bitwiseDecrypt_encList]
  rw [hset]
  exact toOuterMeasure_decryptBits_mapM_ne_le herr bits

/-! ### Quadratic residuosity reduction, concrete bound, and asymptotic security -/

/-- Inner ciphertext sampling and guessing stage of `qrDistinguisher`: places the challenge bit
`m` in the `y`-branch and dummy `false` in the `(-y)`-branch, ordered by `usePos`. -/
@[expose] noncomputable def qrChallenge (adversary : Encryption.Adversary)
    (n N y : ℕ) (usePos m : Bool) (state : List Bool) : ProbComp Bool := do
  let negY := (N - y % N) % N
  let t₁ ← sampleJacobiSign m n N
  let t₂ ← sampleJacobiSign false n N
  let cY := encryptBitNat N y (unitOrOne N t₁)
  let cNegY := encryptBitNat N negY (unitOrOne N t₂)
  let ct := encProd encNat encNat (if usePos then (cY, cNegY) else (cNegY, cY))
  adversary.guess n state ct

/-- **Single-bit QR reduction distinguisher** for Cocks IBE: given a QR challenge `(N, y)` with
`y ∈ J_N^{+1}`, sample a fair branch bit `usePos`, publish `pk = publicKey N (if usePos then y else
(-y mod N))`, run `adversary.choose n pk`, draw a uniform bit `bit`, encrypt `msg_bit` in the
`y`-branch and `false` in the `(-y)`-branch using `sampleJacobiSign`, and return `guess ^^ bit`. -/
@[expose] noncomputable def qrDistinguisher (adversary : Encryption.Adversary)
    (n : ℕ) (input : ℕ × ℕ) : ProbComp Bool := do
  let usePos ← ProbComp.uniform Bool
  let N := input.1
  let y := input.2
  let negY := (N - y % N) % N
  let a := if usePos then y else negY
  let choice ← adversary.choose n (publicKey N a)
  let bit ← ProbComp.uniform Bool
  let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
  let guess ← qrChallenge adversary n N y usePos m (ChoiceOut.state choice)
  return guess ^^ bit

/-- `qrDistinguisher adversary` is uniformly strict PPT whenever `adversary` is. -/
@[program_certificate]
theorem isPPTOn_qrDistinguisher {adversary : Encryption.Adversary} (hA : adversary.IsPPT) :
    IsPPTOn encQRInput encBool (fun input => qrDistinguisher adversary input.1 input.2) := by
  realize_ppt [qrDistinguisher, qrChallenge, publicKey]

private theorem signedUnit_nat_eq (d : ModulusDesc) (usePos : Bool) (y : (ZMod (d.p * d.q))ˣ) :
    (let N := d.p * d.q
     if usePos then y.val.val else (N - y.val.val % N) % N) =
      (if usePos then y else -y : (ZMod (d.p * d.q))ˣ).val.val := by
  cases usePos
  · simp only [Bool.false_eq_true, ↓reduceIte, Units.val_neg]
    exact (val_neg_unit d y).symm
  · rfl

private noncomputable def qrMixBody (adversary : Encryption.Adversary) (n : ℕ)
    (d : ModulusDesc) (y : (ZMod (d.p * d.q))ˣ) (bit : Bool) : Game := do
  let usePos ← PMF.uniformOfFintype Bool
  let N := d.p * d.q
  let negY := (N - y.val.val % N) % N
  let a := if usePos then y.val.val else negY
  let choice ← ProbComp.eval (adversary.choose n (publicKey N a))
  let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
  ProbComp.eval (qrChallenge adversary n N y.val.val usePos m (ChoiceOut.state choice))

private noncomputable def qrMix (setup : ℕ → PMF ModulusDesc)
    (adversary : Encryption.Adversary) (isReal bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  if isReal then
    let y ← PMF.uniformOfFintype (quadResidueSet d.p d.q)
    qrMixBody adversary n d y.val bit
  else
    let y ← PMF.uniformOfFintype (positiveNonresidues d.p d.q)
    qrMixBody adversary n d y.val bit

private theorem eval_qrDistinguisher_eq (adversary : Encryption.Adversary) (n N y : ℕ) :
    ProbComp.eval (qrDistinguisher adversary n (N, y)) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (do
          let usePos ← PMF.uniformOfFintype Bool
          let negY := (N - y % N) % N
          let a := if usePos then y else negY
          let choice ← ProbComp.eval (adversary.choose n (publicKey N a))
          let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
          ProbComp.eval (qrChallenge adversary n N y usePos m (ChoiceOut.state choice))).map
          (· ^^ bit) := by
  simp only [qrDistinguisher, pmf_norm, ProbComp.eval_uniform, PMF.monad_bind_eq_bind]
  pmf_swap

private theorem eval_qrDistinguisher_unit_eq (setup : ℕ → PMF ModulusDesc)
    (adversary : Encryption.Adversary) (n : ℕ)
    (uLaw : ∀ d : ModulusDesc, PMF (ZMod (d.p * d.q))ˣ) :
    ((setup n).bind fun d => (uLaw d).bind fun u =>
      ProbComp.eval (qrDistinguisher adversary n (d.p * d.q, u.val.val))) =
    (PMF.uniformOfFintype Bool).bind fun bit =>
      ((setup n).bind fun d => (uLaw d).bind fun u =>
        qrMixBody adversary n d u bit).map (· ^^ bit) := by
  simp_rw [eval_qrDistinguisher_eq]
  simp only [qrMixBody, pmf_norm, PMF.monad_bind_eq_bind]
  pmf_swap

private theorem eval_qrRealGame_eq (setup : ℕ → PMF ModulusDesc)
    (adversary : Encryption.Adversary) (n : ℕ) :
    qrRealGame setup (qrDistinguisher adversary) n =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (qrMix setup adversary true bit n).map (· ^^ bit) := by
  simp only [qrRealGame, qrMix, ↓reduceIte, PMF.monad_bind_eq_bind]
  simpa only [PMF.bind_map, Function.comp_def] using eval_qrDistinguisher_unit_eq setup adversary n
    fun d => (PMF.uniformOfFintype (quadResidueSet d.p d.q)).map Subtype.val

private theorem eval_qrIdealGame_eq (setup : ℕ → PMF ModulusDesc)
    (adversary : Encryption.Adversary) (n : ℕ) :
    qrIdealGame setup (qrDistinguisher adversary) n =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (qrMix setup adversary false bit n).map (· ^^ bit) := by
  simp only [qrIdealGame, qrMix, Bool.false_eq_true, ↓reduceIte, PMF.monad_bind_eq_bind]
  simpa only [PMF.bind_map, Function.comp_def] using eval_qrDistinguisher_unit_eq setup adversary n
    fun d => (PMF.uniformOfFintype (positiveNonresidues d.p d.q)).map Subtype.val

private theorem advantage_qrChallenge_qnr_step (d : ModulusDesc) {y : (ZMod (d.p * d.q))ˣ}
    (hy : y ∈ positiveNonresidues d.p d.q) (n : ℕ) (m₀ m₁ : Bool) (cont : ℕ → Game) :
    Game.advantage
      ((ProbComp.eval (sampleJacobiSign m₀ n (d.p * d.q))).bind fun t₁ =>
        cont (encryptBitNat (d.p * d.q) y.val.val (unitOrOne (d.p * d.q) t₁)))
      ((ProbComp.eval (sampleJacobiSign m₁ n (d.p * d.q))).bind fun t₁ =>
        cont (encryptBitNat (d.p * d.q) y.val.val (unitOrOne (d.p * d.q) t₁))) ≤
      (1 / 2 ^ n : ℝ≥0) := by
  let N := d.p * d.q
  let k (t₁ : ℕ) : Game := cont (encryptBitNat N y.val.val (unitOrOne N t₁))
  let ideal (b : Bool) : Game := (idealEncryptBit d y.val b).bind fun cY => cont cY.val
  have hstep (b : Bool) :
      Game.advantage ((ProbComp.eval (sampleJacobiSign b n N)).bind k) (ideal b) ≤
        (1 / 2 ^ (n + 1) : ℝ≥0) := by
    have hideal : ideal b =
        ((PMF.uniformOfFintype (jacobiSignSet d.p d.q b)).map fun u => u.val.val.val).bind k := by
      simp only [ideal, idealEncryptBit, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun u => ?_)
      dsimp only [Function.comp_def, k, N]
      rw [unitOrOne_val_coe_unit u.val, encryptBitNat_eq_encryptBit_val d y.val u.val]
    rw [hideal]
    exact Game.advantage_bind_le_of_closeTo (closeTo_sampleJacobiSign d b n) k
  have hnr_eq (b : Bool) : idealEncryptBit d y.val b = idealEncryptBit d y.val false := by
    cases b
    · rfl
    · exact idealEncryptBit_eq_of_mem_positiveNonresidues d hy
  have hstep₀ : Game.advantage ((ProbComp.eval (sampleJacobiSign m₀ n N)).bind k) (ideal m₁) ≤
      (1 / 2 ^ (n + 1) : ℝ≥0) := by
    simpa only [ideal, hnr_eq] using hstep m₀
  have hsum : (1 / 2 ^ (n + 1) : ℝ≥0) + (1 / 2 ^ (n + 1) : ℝ≥0) = (1 / 2 ^ n : ℝ≥0) := by
    rw [pow_succ]; ring
  rw [← hsum]
  game_trans using [hstep₀, hstep m₁]

private theorem advantage_qrChallenge_qnr_le (adversary : Encryption.Adversary)
    (n : ℕ) (d : ModulusDesc) {y : (ZMod (d.p * d.q))ˣ}
    (hy : y ∈ positiveNonresidues d.p d.q) (usePos : Bool) (m₀ m₁ : Bool) (st : List Bool) :
    Game.advantage
      (ProbComp.eval (qrChallenge adversary n (d.p * d.q) y.val.val usePos m₀ st))
      (ProbComp.eval (qrChallenge adversary n (d.p * d.q) y.val.val usePos m₁ st)) ≤
      (1 / 2 ^ n : ℝ≥0) := by
  let N := d.p * d.q
  let negY := (N - y.val.val % N) % N
  let cont (cY : ℕ) : Game :=
    (ProbComp.eval (sampleJacobiSign false n N)).bind fun t₂ =>
      let cNegY := encryptBitNat N negY (unitOrOne N t₂)
      ProbComp.eval (adversary.guess n st (encProd encNat encNat
        (if usePos then (cY, cNegY) else (cNegY, cY))))
  have hrew (b : Bool) :
      ProbComp.eval (qrChallenge adversary n N y.val.val usePos b st) =
        (ProbComp.eval (sampleJacobiSign b n N)).bind fun t₁ =>
          cont (encryptBitNat N y.val.val (unitOrOne N t₁)) := by
    simp only [qrChallenge, pmf_norm, cont, N, negY]
  rw [hrew m₀, hrew m₁]
  exact advantage_qrChallenge_qnr_step d hy n m₀ m₁ cont

private theorem advantage_qrMix_false_le (setup : ℕ → PMF ModulusDesc)
    (adversary : Encryption.Adversary) (n : ℕ) :
    Game.advantage (qrMix setup adversary false false n)
      (qrMix setup adversary false true n) ≤ (1 / 2 ^ n : ℝ≥0) := by
  simp only [qrMix, Bool.false_eq_true, ↓reduceIte, qrMixBody, PMF.monad_bind_eq_bind]
  peel_binds d y usePos choice
  exact advantage_qrChallenge_qnr_le adversary n d y.property usePos
    (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) (ChoiceOut.state choice)

private theorem advantage_qrChallenge_qr_le (adversary : Encryption.Adversary)
    (n : ℕ) (d : ModulusDesc) (hblum : IsBlumModulus d.p d.q)
    (usePos : Bool) {y : (ZMod (d.p * d.q))ˣ} (hy : y ∈ quadResidueSet d.p d.q)
    (m : Bool) (st : List Bool) :
    Game.advantage
      (ProbComp.eval (qrChallenge adversary n (d.p * d.q) y.val.val usePos m st))
      ((ProbComp.eval (encrypt n (publicKey (d.p * d.q)
        (if usePos then y else -y : (ZMod (d.p * d.q))ˣ).val.val) m)).bind fun ct =>
        ProbComp.eval (adversary.guess n st ct)) ≤ (2 / 2 ^ n : ℝ≥0) := by
  let k (ct : List Bool) : Game := ProbComp.eval (adversary.guess n st ct)
  let mkCT (p : ℕ × ℕ) : List Bool := encProd encNat encNat (if usePos then p else (p.2, p.1))
  let idealLhs : Game :=
    ((idealEncryptBit d y.val m).bind fun cY =>
      (idealEncryptBit d (-y.val) false).map fun cNegY => (cY.val, cNegY.val)).bind (k ∘ mkCT)
  let idealRhs : Game :=
    ((idealEncryptPair d (if usePos then y else -y : (ZMod (d.p * d.q))ˣ).val m).map fun p =>
      encProd encNat encNat (p.1.val, p.2.val)).bind k
  have hstep1 : Game.advantage
      (ProbComp.eval (qrChallenge adversary n (d.p * d.q) y.val.val usePos m st)) idealLhs ≤
      (1 / 2 ^ n : ℝ≥0) := by
    have hrew : ProbComp.eval (qrChallenge adversary n (d.p * d.q) y.val.val usePos m st) =
        ((ProbComp.eval (sampleJacobiSign m n (d.p * d.q))).bind fun t₁ =>
          (ProbComp.eval (sampleJacobiSign false n (d.p * d.q))).map fun t₂ =>
            (encryptBitNat (d.p * d.q) y.val.val (unitOrOne (d.p * d.q) t₁),
              encryptBitNat (d.p * d.q) (-y.val).val (unitOrOne (d.p * d.q) t₂))).bind
          (k ∘ mkCT) := by
      simp only [qrChallenge, pmf_norm, ← val_neg_unit d y, k, mkCT, Function.comp_def]
    rw [hrew]
    exact Game.advantage_bind_le_of_closeTo
      (closeTo_sampleJacobiSign_pair d m false n y.val (-y.val)) (k ∘ mkCT)
  have heq_ideal : idealLhs = idealRhs := by
    have hnr := neg_mem_positiveNonresidues_of_mem_quadResidueSet d hblum hy
    have hm_false : idealEncryptBit d (-y.val) false = idealEncryptBit d (-y.val) m := by
      cases m
      · rfl
      · exact (idealEncryptBit_eq_of_mem_positiveNonresidues d hnr).symm
    dsimp only [idealLhs, idealRhs, idealEncryptPair, mkCT]
    rw [hm_false]
    simp only [pmf_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Function.comp_def]
    cases usePos
    · simp only [Bool.false_eq_true, ↓reduceIte, Units.val_neg, neg_neg]
      pmf_swap
    · simp only [↓reduceIte]
  have hstep2 : Game.advantage idealLhs
      ((ProbComp.eval (encrypt n (publicKey (d.p * d.q)
        (if usePos then y else -y : (ZMod (d.p * d.q))ˣ).val.val) m)).bind k) ≤
      (1 / 2 ^ n : ℝ≥0) := by
    rw [heq_ideal, Game.advantage_comm]
    exact Game.advantage_bind_le_of_closeTo
      (closeTo_encrypt_idealEncrypt d (if usePos then y else -y) m n) k
  game_trans using [hstep1, hstep2]

private theorem advantage_qrMix_true_idealPublicKey_le {setup : ℕ → PMF ModulusDesc} {n : ℕ}
    (hblum : ∀ d ∈ (setup n).support, IsBlumModulus d.p d.q)
    (adversary : Encryption.Adversary) (bit : Bool) :
    Game.advantage (qrMix setup adversary true bit n)
      (Encryption.publicKeyGame (idealPublicKeyLaw setup n) encrypt adversary bit n) ≤
      (2 / 2 ^ n : ℝ≥0) := by
  simp only [qrMix, ↓reduceIte, qrMixBody, Encryption.publicKeyGame, Encryption.publicKeyGameOn,
    idealPublicKeyLaw, pmf_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ↓reduceIte]
  peel_binds d
  have hrew_gen (body : ℕ → Game) :
      ((PMF.uniformOfFintype (jacobiPosSet d.p d.q)).bind fun a => body a.val.val.val) =
      (PMF.uniformOfFintype Bool).bind fun usePos =>
        (PMF.uniformOfFintype (quadResidueSet d.p d.q)).bind fun y =>
          body (if usePos then y.val else -y.val : (ZMod (d.p * d.q))ˣ).val.val := by
    rw [← uniform_bool_quadResidueSet_eq_jacobiPosSet d (hblum d d_mem)]
    simp only [pmf_norm]
  rw [hrew_gen fun k =>
    (ProbComp.eval (adversary.choose n (publicKey (d.p * d.q) k))).bind fun choice =>
      (ProbComp.eval (encrypt n (publicKey (d.p * d.q) k)
        (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice))).bind fun ct =>
        ProbComp.eval (adversary.guess n (ChoiceOut.state choice) ct)]
  peel_binds y usePos
  rw [signedUnit_nat_eq d usePos y.val]
  peel_binds choice
  exact advantage_qrChallenge_qr_le adversary n d (hblum d d_mem) usePos y.property
    (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice) (ChoiceOut.state choice)

/-- **Concrete single-bit IND-CPA advantage bound** for probabilistic Cocks encryption
(`keyGen gen`, `encrypt`) reducing to quadratic residuosity (`QuadraticResiduosityHard`): whenever
`gen n` produces `n`-bit Blum moduli, every adversary `adversary` satisfies
`Encryption.advantage ≤ 2 * QR_adv + 15 / 2 ^ n`, where `QR_adv` is the advantage of
`qrDistinguisher adversary`. -/
theorem advantage_game_le_qr {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : Encryption.Adversary) :
    Encryption.advantage (Encryption.game (keyGen gen) encrypt adversary) n ≤
      2 * Game.advantage
        (qrRealGame (fun k => ProbComp.eval (gen k)) (qrDistinguisher adversary) n)
        (qrIdealGame (fun k => ProbComp.eval (gen k)) (qrDistinguisher adversary) n) +
      15 / 2 ^ n := by
  let setup (k : ℕ) : PMF ModulusDesc := ProbComp.eval (gen k)
  let idealPK (bit : Bool) : Game :=
    Encryption.publicKeyGame (idealPublicKeyLaw setup n) encrypt adversary bit n
  have hhop₁ (bit : Bool) :
      Game.advantage
        (ProbComp.eval (Encryption.game (keyGen gen) encrypt adversary bit n)) (idealPK bit) ≤
        5 / 2 ^ n := by
    rw [Encryption.eval_game_eq_publicKeyGame]
    exact Game.advantage_bind_le_of_closeTo (closeTo_keyGen_idealPublicKeyLaw hblum hsize) _
  have hhop₂ (bit : Bool) :
      Game.advantage (idealPK bit) (qrMix setup adversary true bit n) ≤ 2 / 2 ^ n := by
    rw [Game.advantage_comm]
    exact advantage_qrMix_true_idealPublicKey_le hblum adversary bit
  have hmid :
      Game.advantage (qrMix setup adversary true false n) (qrMix setup adversary true true n) ≤
        2 * Game.advantage
          (qrRealGame setup (qrDistinguisher adversary) n)
          (qrIdealGame setup (qrDistinguisher adversary) n) + 1 / 2 ^ n := by
    have hxor := Game.advantage_le_two_mul_uniform_bool_xor
      (fun bit => qrMix setup adversary true bit n)
      (fun bit => qrMix setup adversary false bit n)
    rw [← eval_qrRealGame_eq, ← eval_qrIdealGame_eq] at hxor
    exact hxor.trans (add_le_add le_rfl (advantage_qrMix_false_le setup adversary n))
  dsimp only [Encryption.advantage]
  game_trans using [hhop₁ false, hhop₂ false, hmid, hhop₂ true, hhop₁ true]

/-- **Asymptotic single-bit IND-CPA security** of probabilistic Cocks encryption
(`keyGen gen`, `encrypt`) from `QuadraticResiduosityHard` alone, parameterized by a modulus
generator `gen : ℕ → ProbComp ModulusDesc` returning `n`-bit Blum moduli. -/
theorem indcpa_cocksIBE {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Encryption.INDCPA (keyGen gen) encrypt := by
  intro adversary hA
  have _ := hQR (qrDistinguisher adversary) (isPPTOn_qrDistinguisher hA)
  negligible using fun n => advantage_game_le_qr (hblum n) (hsize n) adversary

/-- Encoded bit length of `publicKey (p * q) a` (`a < p * q`) in terms of an upper bound `B` on
`p.size` and `q.size`. -/
theorem length_publicKey_le {p q a B : ℕ} (hp : p.size ≤ B) (hq : q.size ≤ B) (ha : a < p * q) :
    (publicKey (p * q) a).length ≤ 6 * B + 1 := by
  have hmul : p * q < 2 ^ (2 * B) := by
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul'' (Nat.size_le.mp hp) (Nat.size_le.mp hq)
  have hsizeN : (p * q).bits.length ≤ 2 * B := Nat.size_eq_bits_len _ ▸ Nat.size_le.mpr hmul
  have hsizeA : a.bits.length ≤ 2 * B :=
    Nat.size_eq_bits_len _ ▸ Nat.size_le.mpr (lt_of_lt_of_le ha hmul.le)
  enc_len [publicKey, encNat_apply]

/-- **Asymptotic multi-bit WordINDCPA security** of bitwise Cocks encryption
(`keyGen gen`, `encryptWord`) from `QuadraticResiduosityHard`, whenever `gen n` draws `n`-bit Blum
moduli whose prime bit lengths are bounded by `sizeBound n`. -/
theorem wordINDCPA_cocksIBE {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Encryption.WordINDCPA (keyGen gen) encryptWord := by
  have hpkBound : PolynomiallyBounded (fun n => 6 * sizeBound n + 1) := by fun_prop
  refine (indcpa_cocksIBE hblum hsize hQR).wordINDCPA_bitwiseEncrypt_of_publicKey_length_le
    hpkBound (fun n keys hkeys => ?_) isPPTOn_encrypt
  supp_cases hkeys [keyGen] with ⟨d, hd, usePos, rRaw, _, rfl⟩
  have hposN : 0 < d.p * d.q := Nat.pos_of_ne_zero (NeZero.ne (d.p * d.q))
  refine length_publicKey_le (hupper n d hd).1 (hupper n d hd).2 ?_
  cases usePos <;> exact Nat.mod_lt _ hposN

/-- Multi-bit `WordINDCPA` corollary when the modulus sampler `gen` is itself uniformly strict
PPT (`IsPPTOn encUnary encModulusDesc gen`). -/
theorem wordINDCPA_cocksIBE_of_isPPTOn {gen : ℕ → ProbComp ModulusDesc}
    (hgen : IsPPTOn encUnary encModulusDesc gen)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Encryption.WordINDCPA (keyGen gen) encryptWord :=
  (indcpa_cocksIBE hblum hsize hQR).wordINDCPA_bitwiseEncrypt (isPPTOn_keyGen hgen) isPPTOn_encrypt

end Cslib.Crypto.CocksIBE
