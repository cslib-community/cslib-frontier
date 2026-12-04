/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Protocols.OPRF.DiffieHellman
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Word-level Diffie–Hellman OPRF protocols (`OPRF1` and `OPRF2`)

Building on `CslibFrontier/Crypto/Protocols/OPRF/DiffieHellman.lean`, this module formalizes the
fair-coin word-level interactive algorithms for Protocols `OPRF1` and `OPRF2` of [BonehShoup2023],
Section 11.6.3 (pp. 454–456, eq. (11.21) and Remark 11.3) over a
`DecodablePrimeOrderGroupFamily`:

* **Invertible blinding exponents (`sampleUnitExp`, `expToUnit`, `invExpNat`):** draws
  `r := (m % (q - 1)) + 1` using `n + |encNat (q - 1)|` fair coins via `ProbComp.sampleModNat`,
  yielding a guaranteed nonzero exponent `1 ≤ r < q` in `(ZMod q)ˣ` within statistical distance
  `1 / 2 ^ n` of `PMF.uniformOfFintype (ZMod q)ˣ`, and unblinds with `BinaryGcd.modInv r q` in
  polynomial time.
* **Key generation, blinding, subgroup-validating sender evaluation, and unblinding:**
  `oprfKeyGenWord`, `oprfBlind1Word`, `oprfBlind2Word`, `oprfSenderEvalWord` (validating candidate
  group-element words via `F.isElem`, following Remark 11.3 on p. 456), `oprfUnblind1Word`, and
  `oprfUnblind2Word`, all with uniform strict-PPT / polynomial-time certificates.
* **Correctness and unconditional request privacy:** every honest execution of `OPRF1` or `OPRF2`
  recovers `F.encode d (k • h)` (`oprfUnblind1Word_eval_blind1`, `oprfUnblind2Word_eval_blind2`).
  The receiver's blinded request word in `OPRF1` (for nonzero hashed inputs `h₀, h₁ ≠ 0`) and in
  `OPRF2` (for arbitrary `h₀, h₁`) is statistically blinded within `2 / 2 ^ n`
  (`oprf1_receiver_blindness`, `oprf2_receiver_blindness`), and a deviating `OPRF2` sender adding
  nonzero `dev v ≠ 0` induces the joint `(τ • g, k • h + ρ • g)` distribution within `2 / 2 ^ n`
  (`oprf2_deviating_sender_joint`), lifting the exact `PMF` laws of `DiffieHellman.lean` to
  fair-coin bit strings.

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.expToUnit`, `Cslib.Crypto.Protocols.OPRF.sampleUnitExp`,
  `Cslib.Crypto.Protocols.OPRF.invExpNat`: invertible unit sampling and modular inversion mod `q`.
* `Cslib.Crypto.Protocols.OPRF.OPRFKeyPair`, `Cslib.Crypto.Protocols.OPRF.encOPRFKeyPair`,
  `Cslib.Crypto.Protocols.OPRF.OPRF1BlindState`, `Cslib.Crypto.Protocols.OPRF.encOPRF1BlindState`,
  `Cslib.Crypto.Protocols.OPRF.OPRF2BlindState`, `Cslib.Crypto.Protocols.OPRF.encOPRF2BlindState`:
  wire and state records with `enc_structure` layouts.
* `Cslib.Crypto.Protocols.OPRF.oprfKeyGenWord`, `Cslib.Crypto.Protocols.OPRF.oprfBlind1Word`,
  `Cslib.Crypto.Protocols.OPRF.oprfBlind2Word`, `Cslib.Crypto.Protocols.OPRF.oprfSenderEvalWord`,
  `Cslib.Crypto.Protocols.OPRF.oprfUnblind1Word`, `Cslib.Crypto.Protocols.OPRF.oprfUnblind2Word`:
  fair-coin word-level protocol algorithms.

## Main results

* `Cslib.Crypto.Protocols.OPRF.isPPTOn_sampleUnitExp`,
  `Cslib.Crypto.Protocols.OPRF.closeTo_uniform_sampleUnitExp`: `sampleUnitExp` is uniform strict PPT
  and within `1 / 2 ^ n` of uniform on `(ZMod (F.order d))ˣ`.
* `Cslib.Crypto.Protocols.OPRF.isPPTOn_oprfKeyGenWord`,
  `Cslib.Crypto.Protocols.OPRF.isPPTOn_oprfBlind1Word`,
  `Cslib.Crypto.Protocols.OPRF.isPPTOn_oprfBlind2Word`,
  `Cslib.Crypto.Protocols.OPRF.computableInPolyTime_oprfSenderEvalWord`,
  `Cslib.Crypto.Protocols.OPRF.computableInPolyTime_oprfUnblind1Word`,
  `Cslib.Crypto.Protocols.OPRF.computableInPolyTime_oprfUnblind2Word`: efficiency certificates.
* `Cslib.Crypto.Protocols.OPRF.oprfUnblind1Word_eval_blind1`,
  `Cslib.Crypto.Protocols.OPRF.oprfUnblind2Word_eval_blind2`: word-level correctness.
* `Cslib.Crypto.Protocols.OPRF.oprf1_receiver_blindness`,
  `Cslib.Crypto.Protocols.OPRF.oprf2_receiver_blindness`,
  `Cslib.Crypto.Protocols.OPRF.oprf2_deviating_sender_joint`: fair-coin statistical privacy bounds.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.6.3 (eq. (11.21), `OPRF1`, `OPRF2`, Remark 11.3,
  pp. 454–456).
-/

public section

namespace Cslib.Crypto.Protocols.OPRF

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Invertible exponent sampling and modular inversion -/

/-- Interpret a natural number `r` as a unit in `(ZMod q)ˣ`, returning `1` if `¬ q.Prime` or
`r ≡ 0 [MOD q]`. -/
@[expose] def expToUnit (q r : ℕ) : (ZMod q)ˣ :=
  if h : q.Prime ∧ (r : ZMod q) ≠ 0 then
    letI : Fact q.Prime := ⟨h.1⟩
    Units.mk0 (r : ZMod q) h.2
  else 1

/-- When `q` is prime and `(r : ZMod q) ≠ 0`, `expToUnit q r` coerces back to `(r : ZMod q)`. -/
@[simp] theorem coe_expToUnit_of_ne_zero {q r : ℕ} [Fact q.Prime] (h : (r : ZMod q) ≠ 0) :
    ((expToUnit q r : (ZMod q)ˣ) : ZMod q) = (r : ZMod q) := by
  simp [expToUnit, Fact.out, h]

private theorem natCast_ne_zero_of_pos_lt {q r : ℕ} [Fact q.Prime] (hpos : 1 ≤ r) (hlt : r < q) :
    (r : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hpos hlt

/-- Sample an invertible exponent `r ∈ {1, ..., F.order d - 1}` via `ProbComp.sampleModNat`
with `n + |encNat (F.order d - 1)|` fair coins, within statistical distance `1 / 2 ^ n` of uniform
on `(ZMod (F.order d))ˣ`. -/
@[expose] noncomputable def sampleUnitExp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp ℕ :=
  (· + 1) <$> ProbComp.sampleModNat (n + (encNat (F.order d - 1)).length) (F.order d - 1)

private theorem order_sub_one_pos (F : PrimeOrderGroupFamily) (d : F.Desc) :
    0 < F.order d - 1 :=
  Nat.sub_pos_of_lt (F.prime_order d).one_lt

/-- Every output `r` of `sampleUnitExp F n d` satisfies `1 ≤ r ∧ r < F.order d`. -/
theorem mem_support_sampleUnitExp {F : PrimeOrderGroupFamily} {n : ℕ} {d : F.Desc} {r : ℕ}
    (hr : r ∈ (ProbComp.eval (sampleUnitExp F n d)).support) :
    1 ≤ r ∧ r < F.order d := by
  simp only [sampleUnitExp, ProbComp.eval_map, PMF.mem_support_map_iff,
    ProbComp.eval_sampleModNat] at hr
  obtain ⟨m, hm, rfl⟩ := hr
  have hpos := order_sub_one_pos F d
  obtain ⟨x, _, rfl⟩ := hm
  exact ⟨Nat.succ_pos _, Nat.succ_lt_succ (Nat.mod_lt _ hpos) |>.trans_le
    (Nat.sub_add_cancel (F.prime_order d).pos).le⟩

/-- Every output `r` of `sampleUnitExp F n d` is invertible modulo `F.order d`. -/
theorem natCast_ne_zero_of_mem_support_sampleUnitExp {F : PrimeOrderGroupFamily} {n : ℕ}
    {d : F.Desc} {r : ℕ} (hr : r ∈ (ProbComp.eval (sampleUnitExp F n d)).support) :
    (r : ZMod (F.order d)) ≠ 0 := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  obtain ⟨hpos, hlt⟩ := mem_support_sampleUnitExp hr
  exact natCast_ne_zero_of_pos_lt hpos hlt

/-- `sampleUnitExp` is uniform strict PPT whenever `n` and `d` are computable in polynomial time. -/
@[program_certificate]
theorem isPPTOn_sampleUnitExp {F : PrimeOrderGroupFamily} {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn encNat (fun a => sampleUnitExp F (n a) (d a)) := by
  have hord1 : ComputableInPolyTime (fun a => F.order (d a) - 1) encIn encNat :=
    (F.computableInPolyTime_order.comp hd).binary_sub' (.const 1)
  have hwidth : ComputableInPolyTime
      (fun a => n a + (encNat (F.order (d a) - 1)).length) encIn encUnary :=
    hn.unary_add' ((ComputableInPolyTime.encoding_length encNat).comp hord1)
  have hmod : IsPPTOn encIn encNat
      (fun a => ProbComp.sampleModNat (n a + (encNat (F.order (d a) - 1)).length)
        (F.order (d a) - 1)) :=
    isPPTOn_sampleModNat hwidth hord1
  exact hmod.map_with ((ComputableInPolyTime.snd encIn encNat).binary_add' (.const 1))

private def zmodSubOneEquivUnit (q : ℕ) [Fact q.Prime] : ZMod (q - 1) ≃ (ZMod q)ˣ where
  toFun z :=
    have hlt : z.val + 1 < q := by
      have hpos : 0 < q - 1 := Nat.sub_pos_of_lt (Fact.out (p := q.Prime)).one_lt
      have : NeZero (q - 1) := ⟨hpos.ne'⟩
      have := ZMod.val_lt z
      omega
    expToUnit q (z.val + 1)
  invFun u := ((u : ZMod q).val - 1 : ℕ)
  left_inv z := by
    have hpos : 0 < q - 1 := Nat.sub_pos_of_lt (Fact.out (p := q.Prime)).one_lt
    have : NeZero (q - 1) := ⟨hpos.ne'⟩
    have hlt : z.val + 1 < q := by have := ZMod.val_lt z; omega
    have hne := natCast_ne_zero_of_pos_lt (q := q) (Nat.succ_pos z.val) hlt
    simp only [coe_expToUnit_of_ne_zero hne, ZMod.val_natCast_of_lt hlt, Nat.add_sub_cancel,
      ZMod.natCast_zmod_val]
  right_inv u := by
    have hpos : 0 < q - 1 := Nat.sub_pos_of_lt (Fact.out (p := q.Prime)).one_lt
    have : NeZero (q - 1) := ⟨hpos.ne'⟩
    have hne : (u : ZMod q) ≠ 0 := u.ne_zero
    have hu0 : (u : ZMod q).val ≠ 0 := fun h => hne (by
      rw [← ZMod.natCast_zmod_val (u : ZMod q), h, Nat.cast_zero])
    have hu1 : 1 ≤ (u : ZMod q).val := Nat.pos_of_ne_zero hu0
    have hult : (u : ZMod q).val < q := ZMod.val_lt _
    have hsub : (u : ZMod q).val - 1 < q - 1 := by omega
    apply Units.ext
    simp only [ZMod.val_natCast_of_lt hsub, Nat.sub_add_cancel hu1]
    rw [coe_expToUnit_of_ne_zero (natCast_ne_zero_of_pos_lt hu1 hult), ZMod.natCast_zmod_val]

/-- `sampleUnitExp F n d` projected via `expToUnit` is within statistical distance `1 / 2 ^ n`
of uniform on `(ZMod (F.order d))ˣ`. -/
theorem closeTo_uniform_sampleUnitExp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    CloseTo (PMF.uniformOfFintype (ZMod (F.order d))ˣ)
      ((ProbComp.eval (sampleUnitExp F n d)).map (expToUnit (F.order d)))
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hpos : 0 < F.order d - 1 := order_sub_one_pos F d
  have : NeZero (F.order d - 1) := ⟨hpos.ne'⟩
  let w := n + (encNat (F.order d - 1)).length
  have hbase := (Cslib.Probability.closeTo_uniform_sampleModNat w (F.order d - 1)).map
    (zmodSubOneEquivUnit (F.order d))
  rw [PMF.uniformOfFintype_map_equiv] at hbase
  have hmap : ((ProbComp.eval (ProbComp.sampleModNat w (F.order d - 1))).map
      (Nat.cast : ℕ → ZMod (F.order d - 1))).map (zmodSubOneEquivUnit (F.order d)) =
      (ProbComp.eval (sampleUnitExp F n d)).map (expToUnit (F.order d)) := by
    simp only [sampleUnitExp, ProbComp.eval_map, PMF.map_comp, ProbComp.eval_sampleModNat]
    refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun x _ => ?_
    simp only [Function.comp_apply, zmodSubOneEquivUnit, Equiv.coe_fn_mk,
      ZMod.val_natCast_of_lt (Nat.mod_lt _ hpos)]
  have hord_le : ((F.order d - 1 : ℕ) : ℝ) ≤ 2 ^ (encNat (F.order d - 1)).length := by
    exact_mod_cast (by simpa only [encNat_apply, ← Nat.size_eq_bits_len] using
      (Nat.lt_size_self (F.order d - 1)).le)
  have hdist : (((F.order d - 1 : ℕ) : ℝ≥0∞) / 2 ^ w) ≤ ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_ofNat, ← ENNReal.coe_pow,
      ← ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    calc (((F.order d - 1 : ℕ) : ℝ) / (2 : ℝ) ^ w)
        = (((F.order d - 1 : ℕ) : ℝ) / 2 ^ (encNat (F.order d - 1)).length) / 2 ^ n := by
          simp only [w, Nat.add_comm n, pow_add, div_div]
      _ ≤ 1 / 2 ^ n :=
          div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hord_le) (by positivity)
      _ = ((1 / 2 ^ n : ℝ≥0) : ℝ) := by push_cast; rfl
  rw [hmap] at hbase
  exact hbase.mono hdist

/-- Polynomial-time modular inverse of natural-number exponent `r` modulo `F.order d`. -/
@[expose] def invExpNat (F : PrimeOrderGroupFamily) (d : F.Desc) (r : ℕ) : ℕ :=
  BinaryGcd.modInv r (F.order d)

/-- On any `r` with `(r : ZMod (F.order d)) ≠ 0`, `invExpNat F d r` computes the inverse
`(r : ZMod (F.order d))⁻¹` in `ZMod (F.order d)`. -/
@[simp] theorem natCast_invExpNat {F : PrimeOrderGroupFamily} {d : F.Desc} {r : ℕ}
    (hr : (r : ZMod (F.order d)) ≠ 0) :
    (invExpNat F d r : ZMod (F.order d)) = (r : ZMod (F.order d))⁻¹ := by
  have hp := F.prime_order d
  have hndvd : ¬ F.order d ∣ r := (ZMod.natCast_eq_zero_iff r (F.order d)).not.mp hr
  have hcop : Nat.Coprime r (F.order d) := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  rw [invExpNat, BinaryGcd.modInv_eq_zmod_inv_val hp.pos hcop, ZMod.natCast_zmod_val]

/-- `invExpNat` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_invExpNat {F : PrimeOrderGroupFamily} {γ : Type}
    {encIn : γ ↪ List Bool} {d : γ → F.Desc} {r : γ → ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hr : ComputableInPolyTime r encIn encNat) :
    ComputableInPolyTime (fun a => invExpNat F (d a) (r a)) encIn encNat :=
  hr.binary_modInv' (F.computableInPolyTime_order.comp hd)

/-! ### Word-level OPRF1 and OPRF2 protocols -/

/-- A sender key pair in `OPRF2`: the secret key exponent `k` and public key word
`F.encode d (k • F.generator d)`. -/
@[ext] structure OPRFKeyPair where
  /-- Secret key exponent `k`. -/
  secretKey : ℕ
  /-- Encoded public key group element `F.encode d (k • g)`. -/
  publicKey : List Bool
  deriving DecidableEq

/-- Encoding of `OPRFKeyPair`: binary secret key `secretKey` followed by `publicKey`. -/
enc_structure encOPRFKeyPair : OPRFKeyPair where
  secretKey : encNat, publicKey : encBits

/-- Receiver blinding state in `OPRF1`: the blinding unit exponent `ρ` and blinded request word
`v = F.encode d (ρ • h)`. -/
@[ext] structure OPRF1BlindState where
  /-- Blinding unit exponent `ρ`. -/
  blindExp : ℕ
  /-- Encoded blinded request word `F.encode d (ρ • h)`. -/
  requestWord : List Bool
  deriving DecidableEq

/-- Encoding of `OPRF1BlindState`: binary `blindExp` followed by `requestWord`. -/
enc_structure encOPRF1BlindState : OPRF1BlindState where
  blindExp : encNat, requestWord : encBits

/-- Receiver blinding state in `OPRF2`: the blinding unit exponent `ρ`, the public-key mask `τ`,
and the blinded request word `v = F.encode d (ρ • h + τ • g)`. -/
@[ext] structure OPRF2BlindState where
  /-- Blinding unit exponent `ρ`. -/
  blindExp : ℕ
  /-- Additive mask exponent `τ`. -/
  maskExp : ℕ
  /-- Encoded blinded request word `F.encode d (ρ • h + τ • g)`. -/
  requestWord : List Bool
  deriving DecidableEq

/-- Encoding of `OPRF2BlindState`: binary `blindExp`, binary `maskExp`, and `requestWord`. -/
enc_structure encOPRF2BlindState : OPRF2BlindState where
  blindExp : encNat, maskExp : encNat, requestWord : encBits

/-- Sample an `OPRF2` key pair `(k, F.encode d ((k : ZMod (F.order d)) • F.generator d))` using
`F.sampleExp n d`. -/
@[expose] noncomputable def oprfKeyGenWord (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp OPRFKeyPair :=
  (fun k => ⟨k, F.smul (d, k, F.encode d (F.generator d))⟩) <$> F.sampleExp n d

/-- `oprfKeyGenWord` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_oprfKeyGenWord {F : PrimeOrderGroupFamily} {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn encOPRFKeyPair (fun a => oprfKeyGenWord F (n a) (d a)) := by
  refine (F.isPPTOn_sampleExp hn hd).map_with ?_
  have hd' := hd.comp (ComputableInPolyTime.fst encIn encNat)
  have hk := ComputableInPolyTime.snd encIn encNat
  exact encOPRFKeyPair_mk_polyTime hk
    (F.computableInPolyTime_smul.comp (hd'.prod (hk.prod (F.computableInPolyTime_encode_generator
      hd'))))

/-- Receiver blinding step for `OPRF1` ([BonehShoup2023], Section 11.6.3, pp. 454–455): draw an
invertible exponent `ρ ← sampleUnitExp F n d` and send `F.smul (d, ρ, hWord)`. -/
@[expose] noncomputable def oprfBlind1Word (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (hWord : List Bool) : ProbComp OPRF1BlindState :=
  (fun ρ => ⟨ρ, F.smul (d, ρ, hWord)⟩) <$> sampleUnitExp F n d

/-- `oprfBlind1Word` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_oprfBlind1Word {F : PrimeOrderGroupFamily} {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc} {hWord : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hh : ComputableInPolyTime hWord encIn encBits) :
    IsPPTOn encIn encOPRF1BlindState (fun a => oprfBlind1Word F (n a) (d a) (hWord a)) := by
  refine (isPPTOn_sampleUnitExp hn hd).map_with ?_
  have ha := ComputableInPolyTime.fst encIn encNat
  have hρ := ComputableInPolyTime.snd encIn encNat
  exact encOPRF1BlindState_mk_polyTime hρ
    (F.computableInPolyTime_smul.comp ((hd.comp ha).prod (hρ.prod (hh.comp ha))))

/-- Receiver blinding step for `OPRF2` ([BonehShoup2023], Section 11.6.3, p. 456): draw
`ρ ← sampleUnitExp F n d` and `τ ← F.sampleExp n d`, and compute
`F.add (d, F.smul (d, ρ, hWord), F.smul (d, τ, F.encode d (F.generator d)))`. -/
@[expose] noncomputable def oprfBlind2Word (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (hWord : List Bool) : ProbComp OPRF2BlindState := do
  let ρ ← sampleUnitExp F n d
  (fun τ =>
      ⟨ρ, τ, F.add (d, F.smul (d, ρ, hWord), F.smul (d, τ, F.encode d (F.generator d)))⟩) <$>
    F.sampleExp n d

/-- `oprfBlind2Word` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_oprfBlind2Word {F : PrimeOrderGroupFamily} {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc} {hWord : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hh : ComputableInPolyTime hWord encIn encBits) :
    IsPPTOn encIn encOPRF2BlindState (fun a => oprfBlind2Word F (n a) (d a) (hWord a)) := by
  refine (isPPTOn_sampleUnitExp hn hd).bind_with ?_
  refine (F.isPPTOn_sampleExp (hn.comp (ComputableInPolyTime.fst encIn encNat))
    (hd.comp (ComputableInPolyTime.fst encIn encNat))).map_with ?_
  have hρ := (ComputableInPolyTime.snd encIn encNat).comp
    (ComputableInPolyTime.fst (encProd encIn encNat) encNat)
  have hτ := ComputableInPolyTime.snd (encProd encIn encNat) encNat
  have ha := (ComputableInPolyTime.fst encIn encNat).comp
    (ComputableInPolyTime.fst (encProd encIn encNat) encNat)
  have hd' := hd.comp ha
  have hreq := F.computableInPolyTime_add.comp (hd'.prod
    ((F.computableInPolyTime_smul.comp (hd'.prod (hρ.prod (hh.comp ha)))).prod
      (F.computableInPolyTime_smul.comp (hd'.prod
        (hτ.prod (F.computableInPolyTime_encode_generator hd'))))))
  exact encOPRF2BlindState_mk_polyTime hρ hτ hreq

/-- Honest sender evaluation in `OPRF1` and `OPRF2` with subgroup validation
([BonehShoup2023], Remark 11.3, p. 456): reject candidate words outside `Set.range (F.encode d)`
with `none`, and otherwise return `some (F.smul (d, k, vWord))`. -/
@[expose] def oprfSenderEvalWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (k : ℕ)
    (vWord : List Bool) : Option (List Bool) :=
  if F.isElem (d, vWord) then some (F.smul (d, k, vWord)) else none

/-- `oprfSenderEvalWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_oprfSenderEvalWord {F : DecodablePrimeOrderGroupFamily}
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {k : γ → ℕ} {vWord : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hk : ComputableInPolyTime k encIn encNat)
    (hv : ComputableInPolyTime vWord encIn encBits) :
    ComputableInPolyTime (fun a => oprfSenderEvalWord F (d a) (k a) (vWord a))
      encIn (encOption encBits) :=
  (F.computableInPolyTime_isElem.comp (hd.prod hv)).ite'
    ((ComputableInPolyTime.optionSome encBits).comp
      (F.computableInPolyTime_smul.comp (hd.prod (hk.prod hv)))) (.const none)

/-- Receiver unblinding in `OPRF1`: multiply `wWord` by `invExpNat F d ρ`. -/
@[expose] def oprfUnblind1Word (F : PrimeOrderGroupFamily) (d : F.Desc) (ρ : ℕ)
    (wWord : List Bool) : List Bool :=
  F.smul (d, invExpNat F d ρ, wWord)

/-- `oprfUnblind1Word` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_oprfUnblind1Word {F : PrimeOrderGroupFamily} {γ : Type}
    {encIn : γ ↪ List Bool} {d : γ → F.Desc} {ρ : γ → ℕ} {wWord : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hρ : ComputableInPolyTime ρ encIn encNat)
    (hw : ComputableInPolyTime wWord encIn encBits) :
    ComputableInPolyTime (fun a => oprfUnblind1Word F (d a) (ρ a) (wWord a)) encIn encBits :=
  F.computableInPolyTime_smul.comp (hd.prod ((computableInPolyTime_invExpNat hd hρ).prod hw))

/-- Receiver unblinding in `OPRF2`: subtract `τ • pkWord` (implemented additively as
`(F.order d - 1) • (τ • pkWord)`) and multiply by `invExpNat F d ρ`. -/
@[expose] def oprfUnblind2Word (F : PrimeOrderGroupFamily) (d : F.Desc) (pkWord : List Bool)
    (ρ τ : ℕ) (wWord : List Bool) : List Bool :=
  let negTauU := F.smul (d, F.order d - 1, F.smul (d, τ, pkWord))
  F.smul (d, invExpNat F d ρ, F.add (d, wWord, negTauU))

/-- `oprfUnblind2Word` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_oprfUnblind2Word {F : PrimeOrderGroupFamily} {γ : Type}
    {encIn : γ ↪ List Bool} {d : γ → F.Desc} {pkWord : γ → List Bool} {ρ τ : γ → ℕ}
    {wWord : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pkWord encIn encBits)
    (hρ : ComputableInPolyTime ρ encIn encNat)
    (hτ : ComputableInPolyTime τ encIn encNat)
    (hw : ComputableInPolyTime wWord encIn encBits) :
    ComputableInPolyTime (fun a => oprfUnblind2Word F (d a) (pkWord a) (ρ a) (τ a) (wWord a))
      encIn encBits := by
  have htauU := F.computableInPolyTime_smul.comp (hd.prod (hτ.prod hpk))
  have hneg := F.computableInPolyTime_smul.comp
    (hd.prod (((F.computableInPolyTime_order.comp hd).binary_sub' (.const 1)).prod htauU))
  exact F.computableInPolyTime_smul.comp
    (hd.prod ((computableInPolyTime_invExpNat hd hρ).prod
      (F.computableInPolyTime_add.comp (hd.prod (hw.prod hneg)))))

/-! ### Correctness on encoded group elements -/

/-- On an encoded element `F.encode d w` and invertible `ρ`, `oprfUnblind1Word` computes
`F.encode d ((expToUnit (F.order d) ρ)⁻¹ • w)`. -/
theorem oprfUnblind1Word_encode {F : PrimeOrderGroupFamily} {d : F.Desc} {ρ : ℕ}
    [Fact (F.order d).Prime] (hρ : (ρ : ZMod (F.order d)) ≠ 0) (w : F.Carrier d) :
    oprfUnblind1Word F d ρ (F.encode d w) =
      F.encode d ((expToUnit (F.order d) ρ)⁻¹ • w) := by
  simp only [oprfUnblind1Word, F.smul_encode, natCast_invExpNat hρ, Units.smul_def,
    Units.val_inv_eq_inv_val, coe_expToUnit_of_ne_zero hρ]

/-- On encoded `pk = F.encode d u`, reply `F.encode d w`, and invertible `ρ`, `oprfUnblind2Word`
computes `F.encode d (maskedUnblind u (expToUnit (F.order d) ρ) (τ : ZMod (F.order d)) w)`. -/
theorem oprfUnblind2Word_encode {F : PrimeOrderGroupFamily} {d : F.Desc} {u w : F.Carrier d}
    {ρ : ℕ} [Fact (F.order d).Prime] (hρ : (ρ : ZMod (F.order d)) ≠ 0) (τ : ℕ) :
    oprfUnblind2Word F d (F.encode d u) ρ τ (F.encode d w) =
      F.encode d (maskedUnblind u (expToUnit (F.order d) ρ) (τ : ZMod (F.order d)) w) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hsub1 : ((F.order d - 1 : ℕ) : ZMod (F.order d)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    norm_cast
    rw [Nat.sub_add_cancel (F.prime_order d).pos, ZMod.natCast_self]
  simp only [oprfUnblind2Word, maskedUnblind, F.smul_encode, F.add_encode,
    natCast_invExpNat hρ, hsub1, neg_one_smul, ← sub_eq_add_neg, Units.smul_def,
    Units.val_inv_eq_inv_val, coe_expToUnit_of_ne_zero hρ]

/-- **Word-level correctness of `OPRF1`**: for every hashed point `h`, key `k`, and supported
blinding state `st` from `oprfBlind1Word`, the subgroup-validated sender responds with `some w`
and `oprfUnblind1Word` recovers `F.encode d ((k : ZMod (F.order d)) • h)`. -/
theorem oprfUnblind1Word_eval_blind1 {F : DecodablePrimeOrderGroupFamily} {n : ℕ} {d : F.Desc}
    (k : ℕ) (h : F.Carrier d) {st : OPRF1BlindState}
    (hst : st ∈ (ProbComp.eval (oprfBlind1Word F.toPrimeOrderGroupFamily n d
      (F.encode d h))).support) :
    ∃ wWord, oprfSenderEvalWord F d k st.requestWord = some wWord ∧
      oprfUnblind1Word F.toPrimeOrderGroupFamily d st.blindExp wWord =
        F.encode d ((k : ZMod (F.order d)) • h) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simp only [oprfBlind1Word, ProbComp.eval_map, PMF.mem_support_map_iff] at hst
  obtain ⟨ρ, hρsup, rfl⟩ := hst
  have hρne := natCast_ne_zero_of_mem_support_sampleUnitExp hρsup
  refine ⟨F.encode d ((k : ZMod (F.order d)) • (ρ : ZMod (F.order d)) • h), ?_, ?_⟩
  · simp [oprfSenderEvalWord, F.smul_encode]
  · rw [oprfUnblind1Word_encode hρne, Units.smul_def, Units.val_inv_eq_inv_val,
      coe_expToUnit_of_ne_zero hρne, smul_smul, smul_smul, mul_comm (ρ : ZMod (F.order d))⁻¹ _,
      mul_assoc, inv_mul_cancel₀ hρne, mul_one]

/-- **Word-level correctness of `OPRF2`**: for every hashed point `h`, key `k`, and supported
blinding state `st` from `oprfBlind2Word`, the subgroup-validated sender responds with `some w`
and `oprfUnblind2Word` under `pk = F.encode d ((k : ZMod (F.order d)) • F.generator d)`
recovers `F.encode d ((k : ZMod (F.order d)) • h)`. -/
theorem oprfUnblind2Word_eval_blind2 {F : DecodablePrimeOrderGroupFamily} {n : ℕ} {d : F.Desc}
    (k : ℕ) (h : F.Carrier d) {st : OPRF2BlindState}
    (hst : st ∈ (ProbComp.eval (oprfBlind2Word F.toPrimeOrderGroupFamily n d
      (F.encode d h))).support) :
    ∃ wWord, oprfSenderEvalWord F d k st.requestWord = some wWord ∧
      oprfUnblind2Word F.toPrimeOrderGroupFamily d
        (F.encode d ((k : ZMod (F.order d)) • F.generator d))
        st.blindExp st.maskExp wWord =
        F.encode d ((k : ZMod (F.order d)) • h) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simp only [oprfBlind2Word, ProbComp.eval_bind, ProbComp.eval_map, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff] at hst
  obtain ⟨ρ, hρsup, τ, _, rfl⟩ := hst
  have hρne := natCast_ne_zero_of_mem_support_sampleUnitExp hρsup
  let ρu := expToUnit (F.order d) ρ
  have hreq : F.add (d, F.smul (d, ρ, F.encode d h),
      F.smul (d, τ, F.encode d (F.generator d))) =
      F.encode d (maskedBlind (F.generator d) ρu (τ : ZMod (F.order d)) h) := by
    simp only [maskedBlind, F.smul_encode, F.add_encode, Units.smul_def, ρu,
      coe_expToUnit_of_ne_zero hρne]
  refine ⟨F.encode d ((k : ZMod (F.order d)) •
      maskedBlind (F.generator d) ρu (τ : ZMod (F.order d)) h), ?_, ?_⟩
  · dsimp only
    rw [hreq, oprfSenderEvalWord, ite_eq_left (F.isElem_encode d _), F.smul_encode]
  · rw [oprfUnblind2Word_encode hρne τ, maskedUnblind_smul_maskedBlind]

/-! ### Unconditional receiver request privacy and deviating-sender joint law -/

/-- **Receiver request privacy for `OPRF1`** ([BonehShoup2023], Section 11.6.3, p. 455):
for any two nonzero hashed inputs `h₀ ≠ 0` and `h₁ ≠ 0` in `F.Carrier d`, the fair-coin blinded
request words from `oprfBlind1Word` are within statistical distance `2 / 2 ^ n`. -/
theorem oprf1_receiver_blindness (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {h₀ h₁ : F.Carrier d} (hh₀ : h₀ ≠ 0) (hh₁ : h₁ ≠ 0) :
    CloseTo
      ((ProbComp.eval (oprfBlind1Word F n d (F.encode d h₀))).map OPRF1BlindState.requestWord)
      ((ProbComp.eval (oprfBlind1Word F n d (F.encode d h₁))).map OPRF1BlindState.requestWord)
      ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hlaw (h : F.Carrier d) :
      ((ProbComp.eval (oprfBlind1Word F n d (F.encode d h))).map OPRF1BlindState.requestWord) =
        ((ProbComp.eval (sampleUnitExp F n d)).map (expToUnit (F.order d))).map
          fun ρ : (ZMod (F.order d))ˣ => F.encode d (ρ • h) := by
    simp only [oprfBlind1Word, ProbComp.eval_map, PMF.map_comp]
    refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun ρ hρ => ?_
    have hρne := natCast_ne_zero_of_mem_support_sampleUnitExp hρ
    simp [F.smul_encode, Units.smul_def, coe_expToUnit_of_ne_zero hρne]
  have hid :
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
          fun ρ : (ZMod (F.order d))ˣ => F.encode d (ρ • h₀)) =
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
          fun ρ : (ZMod (F.order d))ˣ => F.encode d (ρ • h₁) := by
    simp only [← PMF.bind_pure_comp, Function.comp_def]
    exact (uniformOfFintype_bind_units_smul_of_ne_zero (F.smul_generator_surjective d) hh₀
      (fun y => PMF.pure (F.encode d y))).trans
      (uniformOfFintype_bind_units_smul_of_ne_zero (F.smul_generator_surjective d) hh₁
        (fun y => PMF.pure (F.encode d y))).symm
  have hc (h : F.Carrier d) :
      CloseTo
        ((ProbComp.eval (oprfBlind1Word F n d (F.encode d h))).map OPRF1BlindState.requestWord)
        ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
          fun ρ : (ZMod (F.order d))ˣ => F.encode d (ρ • h))
        ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [hlaw h]
    exact ((closeTo_uniform_sampleUnitExp F n d).symm).map _
  refine ((hc h₀).trans (by rw [hid]; exact (hc h₁).symm)).mono (le_of_eq ?_)
  norm_cast
  ring

private theorem oprfBlind2Word_request_eq (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (h : F.Carrier d) :
    ((ProbComp.eval (oprfBlind2Word F n d (F.encode d h))).map OPRF2BlindState.requestWord) =
      ((ProbComp.eval (sampleUnitExp F n d)).map (expToUnit (F.order d))).bind
        fun ρ : (ZMod (F.order d))ˣ =>
          ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
            fun τ => F.encode d (maskedBlind (F.generator d) ρ τ h) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simp only [oprfBlind2Word, ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind, PMF.map_comp,
    PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ρ hρ => ?_
  have hρne := natCast_ne_zero_of_mem_support_sampleUnitExp hρ
  congr 1 with τ
  simp [Function.comp_apply, maskedBlind, F.smul_encode, F.add_encode, Units.smul_def,
    coe_expToUnit_of_ne_zero hρne]

/-- **Receiver request privacy for `OPRF2`** ([BonehShoup2023], Section 11.6.3, p. 456):
for any two hashed inputs `h₀, h₁ : F.Carrier d` (with no nonzero restriction), the fair-coin
blinded request words from `oprfBlind2Word` are within statistical distance `2 / 2 ^ n`. -/
theorem oprf2_receiver_blindness (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (h₀ h₁ : F.Carrier d) :
    CloseTo
      ((ProbComp.eval (oprfBlind2Word F n d (F.encode d h₀))).map OPRF2BlindState.requestWord)
      ((ProbComp.eval (oprfBlind2Word F n d (F.encode d h₁))).map OPRF2BlindState.requestWord)
      ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let gLaw : PMF (List Bool) :=
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun τ => F.encode d (τ • F.generator d)
  have hc (h : F.Carrier d) :
      CloseTo
        ((ProbComp.eval (oprfBlind2Word F n d (F.encode d h))).map OPRF2BlindState.requestWord)
        gLaw ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [oprfBlind2Word_request_eq, ← PMF.bind_const
      ((ProbComp.eval (sampleUnitExp F n d)).map (expToUnit (F.order d))) gLaw]
    refine CloseTo.bind_right _ fun ρ _ => ?_
    have hid :
        ((PMF.uniformOfFintype (ZMod (F.order d))).map
            fun τ => F.encode d (maskedBlind (F.generator d) ρ τ h)) = gLaw := by
      simpa only [← PMF.bind_pure_comp, Function.comp_def, gLaw] using
        uniformOfFintype_bind_maskedBlind (F.smul_generator_surjective d) ρ h
          (fun y => PMF.pure (F.encode d y))
    rw [← hid]
    exact ((F.closeTo_uniform_sampleExp n d).symm).map _
  refine ((hc h₀).trans (hc h₁).symm).mono (le_of_eq ?_)
  norm_cast
  ring

/-- **Joint law of `(requestWord, unblindedWord)` against a deviating `OPRF2` sender**
([BonehShoup2023], Section 11.6.3, p. 456): when a deviating sender responds to `v` with
`k • v + dev v` satisfying `∀ v, dev v ≠ 0`, the fair-coin receiver's message word and unblinded
element are within statistical distance `2 / 2 ^ n` of `(F.encode d (τ • g), k • h + ρ • g)` for
independent uniform `τ : ZMod (F.order d)` and `ρ : (ZMod (F.order d))ˣ`. -/
theorem oprf2_deviating_sender_joint (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d)) (h : F.Carrier d) (dev : F.Carrier d → F.Carrier d)
    (hdev : ∀ v, dev v ≠ 0) :
    CloseTo
      ((ProbComp.eval (oprfBlind2Word F n d (F.encode d h))).map fun st =>
        (st.requestWord,
          maskedUnblind (k • F.generator d) (expToUnit (F.order d) st.blindExp)
            (st.maskExp : ZMod (F.order d))
            (k • maskedBlind (F.generator d) (expToUnit (F.order d) st.blindExp)
              (st.maskExp : ZMod (F.order d)) h +
              dev (maskedBlind (F.generator d) (expToUnit (F.order d) st.blindExp)
                (st.maskExp : ZMod (F.order d)) h))))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ =>
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun ρ =>
          (F.encode d (τ • F.generator d), k • h + ρ • F.generator d))
      ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let body (ρ : (ZMod (F.order d))ˣ) (τ : ZMod (F.order d)) : List Bool × F.Carrier d :=
    let v := maskedBlind (F.generator d) ρ τ h
    (F.encode d v, maskedUnblind (k • F.generator d) ρ τ (k • v + dev v))
  have hreal :
      ((ProbComp.eval (oprfBlind2Word F n d (F.encode d h))).map fun st =>
        (st.requestWord,
          maskedUnblind (k • F.generator d) (expToUnit (F.order d) st.blindExp)
            (st.maskExp : ZMod (F.order d))
            (k • maskedBlind (F.generator d) (expToUnit (F.order d) st.blindExp)
              (st.maskExp : ZMod (F.order d)) h +
              dev (maskedBlind (F.generator d) (expToUnit (F.order d) st.blindExp)
                (st.maskExp : ZMod (F.order d)) h)))) =
      ((ProbComp.eval (sampleUnitExp F n d)).map (expToUnit (F.order d))).bind fun ρ =>
        ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
          fun τ => body ρ τ := by
    simp only [oprfBlind2Word, ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind, PMF.map_comp,
      PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ρ hρ => ?_
    have hρne := natCast_ne_zero_of_mem_support_sampleUnitExp hρ
    refine congrArg (fun f => PMF.map f (F.sampleExp n d).eval) (funext fun τ => Prod.ext ?_ rfl)
    simp [body, maskedBlind, F.smul_encode, F.add_encode, Units.smul_def,
      coe_expToUnit_of_ne_zero hρne]
  have hideal :
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun ρ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun τ => body ρ τ) =
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ =>
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun ρ =>
          (F.encode d (τ • F.generator d), k • h + ρ • F.generator d)) := by
    simp only [← PMF.bind_pure_comp, body]
    exact uniformOfFintype_bind_maskedUnblind_add_of_ne_zero (F.smul_generator_surjective d)
      k h dev hdev fun v w => PMF.pure (F.encode d v, w)
  have hmid : CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun ρ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun τ => body ρ τ)
      (((ProbComp.eval (sampleUnitExp F n d)).map (expToUnit (F.order d))).bind fun ρ =>
        ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
          fun τ => body ρ τ)
      ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    refine ((closeTo_uniform_sampleUnitExp F n d).bind fun ρ _ =>
      (F.closeTo_uniform_sampleExp n d).map (fun τ => body ρ τ)).mono (le_of_eq ?_)
    norm_cast
    ring
  rw [hreal, ← hideal]
  exact hmid.symm

end Cslib.Crypto.Protocols.OPRF
