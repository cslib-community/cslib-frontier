/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.HigherResiduosity
public import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PPT
import Mathlib.Data.ZMod.Units

/-!
# Naccache–Stern encryption on binary words and IND-CPA security

The probabilistic Naccache–Stern public-key encryption scheme on binary words, built over valid key
descriptors (`NaccacheStern.KeyDesc`) and proved IND-CPA secure (`Encryption.INDCPAOn`) under
decisional higher residuosity (`HigherResiduosityHard`).

## Main definitions

* `Cslib.Crypto.NaccacheStern.validMessages`: message-pair admissibility `m₀ < σ ∧ m₁ < σ`.
* `Cslib.Crypto.NaccacheStern.keyGen`, `Cslib.Crypto.NaccacheStern.encrypt`,
  `Cslib.Crypto.NaccacheStern.decryptDesc`: key generation, encryption, and decryption over words.
* `Cslib.Crypto.NaccacheStern.hrDistinguisher`: explicit uniform strict PPT reduction from
  IND-CPA distinguishing to `HigherResiduosityHard`.

## Main results

* `Cslib.Crypto.NaccacheStern.isPPTOn_keyGen`, `Cslib.Crypto.NaccacheStern.isPPTOn_encrypt`,
  `Cslib.Crypto.NaccacheStern.isPPTOn_hrDistinguisher`: uniform strict PPT certificates.
* `Cslib.Crypto.NaccacheStern.decryptDesc_encrypt`: correctness of word decryption under valid
  descriptors.
* `Cslib.Crypto.NaccacheStern.HigherResiduosityHard.indcpaOn`: Naccache–Stern encryption satisfies
  `Encryption.INDCPAOn` under `HigherResiduosityHard` when key primes have at least `n` bits.
-/

public section

namespace Cslib.Crypto.NaccacheStern

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Public-key projections and scheme algorithms -/

/-- Modulus `N` extracted from an encoded Naccache–Stern public key `pk`. -/
@[expose] def pkModulus (pk : List Bool) : ℕ := ofBits (undelimit pk)

/-- Message modulus `σ` extracted from an encoded Naccache–Stern public key `pk`. -/
@[expose] def pkSigma (pk : List Bool) : ℕ := ofBits (undelimit (dropDelimited pk))

/-- Generator `gVal` extracted from an encoded Naccache–Stern public key `pk`. -/
@[expose] def pkGen (pk : List Bool) : ℕ := ofBits (dropDelimited (dropDelimited pk))

theorem pkModulus_encPK (N σ gVal : ℕ) : pkModulus (encPK (N, σ, gVal)) = N := by
  simp [pkModulus, encPK]

theorem pkSigma_encPK (N σ gVal : ℕ) : pkSigma (encPK (N, σ, gVal)) = σ := by
  simp [pkSigma, encPK]

theorem pkGen_encPK (N σ gVal : ℕ) : pkGen (encPK (N, σ, gVal)) = gVal := by
  simp [pkGen, encPK]

/-- Challenge-pair admissibility for Naccache–Stern IND-CPA: both messages lie below `pkSigma pk`.
-/
@[expose] def validMessages (_ : ℕ) (pk : List Bool) (m₀ m₁ : ℕ) : Bool :=
  decide (m₀ < pkSigma pk ∧ m₁ < pkSigma pk)

/-- Naccache–Stern ciphertext formula `g ^ m * r ^ σ mod N` computed with `powMod`. -/
@[expose] def ciphertext (N σ gVal m r : ℕ) : ℕ :=
  powMod N gVal m * powMod N r σ % N

/-- Naccache–Stern key generation over a descriptor generator `gen`: draw `d ← gen n` and output
`pk = encPK (d.modulus, d.sigma, d.gVal)` and `sk = encKeyDesc d`. -/
@[expose] noncomputable def keyGen (gen : ℕ → ProbComp KeyDesc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d ← gen n
  return (encPK (d.modulus, d.sigma, d.gVal), encKeyDesc d)

/-- Naccache–Stern probabilistic encryption of `m` under `pk`: draw `r < N` from `n + |N|` fair
coins, replace non-units by `1` (`unitOrOne`), and output `g ^ m * r' ^ σ mod N`. -/
@[expose] noncomputable def encrypt (n : ℕ) (pk : List Bool) (m : ℕ) : ProbComp (List Bool) := do
  let N := pkModulus pk
  let r ← ProbComp.sampleModNat (n + (encNat N).length) N
  return encNat (ciphertext N (pkSigma pk) (pkGen pk) m (unitOrOne N r))

/-- Decryption of a binary ciphertext word `ct` using a key descriptor `d`. -/
@[expose] def decryptDesc (d : KeyDesc) (ct : List Bool) : Option ℕ :=
  if hc : Nat.Coprime (ofBits ct) d.modulus then
    dec d.p d.q (listFactors d.s) d.gen (ZMod.unitOfCoprime (ofBits ct) hc)
  else
    none

/-! ### Efficiency and correctness -/

private theorem computableInPolyTime_pkModulus {α : Type} {enc : α ↪ List Bool}
    {pk : α → List Bool} (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun a => pkModulus (pk a)) enc encNat := by
  unfold pkModulus
  exact ComputableInPolyTime.bitsToNat.comp' (ComputableInPolyTime.undelimit.comp' hpk)

private theorem computableInPolyTime_pkSigma {α : Type} {enc : α ↪ List Bool}
    {pk : α → List Bool} (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun a => pkSigma (pk a)) enc encNat := by
  unfold pkSigma
  exact ComputableInPolyTime.bitsToNat.comp'
    (ComputableInPolyTime.undelimit.comp' (ComputableInPolyTime.dropDelimited.comp' hpk))

private theorem computableInPolyTime_pkGen {α : Type} {enc : α ↪ List Bool}
    {pk : α → List Bool} (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun a => pkGen (pk a)) enc encNat := by
  unfold pkGen
  exact ComputableInPolyTime.bitsToNat.comp'
    (ComputableInPolyTime.dropDelimited.comp' (ComputableInPolyTime.dropDelimited.comp' hpk))

private theorem computableInPolyTime_ciphertext {α : Type} {enc : α ↪ List Bool}
    {N σ gVal m r : α → ℕ}
    (hN : ComputableInPolyTime N enc encNat) (hσ : ComputableInPolyTime σ enc encNat)
    (hg : ComputableInPolyTime gVal enc encNat) (hm : ComputableInPolyTime m enc encNat)
    (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun a => ciphertext (N a) (σ a) (gVal a) (m a) (r a)) enc encNat := by
  unfold ciphertext
  exact .binary_mod' (.binary_mul' (computableInPolyTime_powMod hN hg hm)
    (computableInPolyTime_powMod hN hr hσ)) hN

private theorem computableInPolyTime_keyDescVal :
    ComputableInPolyTime (Subtype.val : KeyDesc → (ℕ × ℕ) × (List ℕ × ℕ))
      encKeyDesc (encProd (encProd encNat encNat) (encProd (encList encNat) encNat)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- `keyGen gen` is uniformly strict PPT whenever `gen` is. -/
theorem isPPTOn_keyGen {gen : ℕ → ProbComp KeyDesc} (hgen : IsPPTOn encUnary encKeyDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen gen) := by
  unfold keyGen
  have hd := computableInPolyTime_keyDescVal.comp (.snd encUnary encKeyDesc)
  have hN : ComputableInPolyTime (fun x : ℕ × KeyDesc => x.2.modulus)
      (encProd encUnary encKeyDesc) encNat := .binary_mul' hd.fst'.fst' hd.fst'.snd'
  have hσ : ComputableInPolyTime (fun x : ℕ × KeyDesc => x.2.sigma)
      (encProd encUnary encKeyDesc) encNat := by
    have heq : (fun x : ℕ × KeyDesc => x.2.sigma) = fun x => x.2.s.prod :=
      funext fun x => x.2.sigma_eq_prod
    rw [heq]
    exact ComputableInPolyTime.binary_prod.comp' hd.snd'.fst'
  have hg : ComputableInPolyTime (fun x : ℕ × KeyDesc => x.2.gVal)
      (encProd encUnary encKeyDesc) encNat := hd.snd'.snd'
  have hpk := (hN.prod (hσ.prod hg)).encoding_comp
  have hsk := (ComputableInPolyTime.snd encUnary encKeyDesc).encoding_comp
  exact hgen.bind_with (hpk.prod hsk).isPPTOn

/-- `encrypt` is uniformly strict PPT. -/
theorem isPPTOn_encrypt :
    IsPPTOn (encProd encUnary (encProd encBits encNat)) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m) := by
  unfold encrypt
  let E := encProd encUnary (encProd encBits encNat)
  have hpk : ComputableInPolyTime (fun x : ℕ × List Bool × ℕ => x.2.1) E encBits :=
    (ComputableInPolyTime.snd encUnary (encProd encBits encNat)).fst'
  have hN := computableInPolyTime_pkModulus hpk
  have hwidth : ComputableInPolyTime (fun x : ℕ × List Bool × ℕ =>
      x.1 + (encNat (pkModulus x.2.1)).length) E encUnary :=
    (ComputableInPolyTime.fst encUnary (encProd encBits encNat)).unary_add'
      ((ComputableInPolyTime.encoding_length encNat).comp hN)
  have hpk' := hpk.comp' (ComputableInPolyTime.fst E encNat)
  have hN' := hN.comp' (ComputableInPolyTime.fst E encNat)
  have hσ' := computableInPolyTime_pkSigma hpk'
  have hg' := computableInPolyTime_pkGen hpk'
  have hm := (ComputableInPolyTime.snd encUnary (encProd encBits encNat)).snd'.comp'
    (ComputableInPolyTime.fst E encNat)
  have hr := ComputableInPolyTime.snd E encNat
  exact (isPPTOn_sampleModNat hwidth hN).bind_with
    (computableInPolyTime_ciphertext hN' hσ' hg' hm
      (computableInPolyTime_unitOrOne hN' hr)).encoding_comp.isPPTOn

/-- **Perfect correctness of Naccache–Stern word encryption**: for any `m < d.sigma` and any
ciphertext `ct` in the support of `encrypt n (encPK (d.modulus, d.sigma, d.gVal)) m`, decrypting
with `d` returns `some m`. -/
theorem decryptDesc_encrypt {d : KeyDesc} {n m : ℕ} (hm : m < d.sigma) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (encPK (d.modulus, d.sigma, d.gVal)) m)).support) :
    decryptDesc d ct = some m := by
  simp only [encrypt, pkModulus_encPK, pkSigma_encPK, pkGen_encPK, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hct
  obtain ⟨r, _, rfl⟩ := hct
  set r' := unitOrOne d.modulus r
  have hr' : r'.Coprime d.modulus := coprime_unitOrOne d.modulus r
  have hcop_ct : (ciphertext d.modulus d.sigma d.gVal m r').Coprime d.modulus := by
    rw [ciphertext, Nat.Coprime, (Nat.mod_modEq _ d.modulus).gcd_eq]
    exact (coprime_powMod d.property.g_coprime m).mul_left (coprime_powMod hr' d.sigma)
  have hc_eq : ZMod.unitOfCoprime (ofBits (encNat (ciphertext d.modulus d.sigma d.gVal m r')))
      (by rwa [ofBits_encNat]) =
      enc d.p d.q (listFactors d.s) d.gen m (ZMod.unitOfCoprime r' hr') := by
    simp only [Units.ext_iff, ZMod.coe_unitOfCoprime, ofBits_encNat, ciphertext,
      powMod_of_ne_zero (NeZero.ne _), ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, enc,
      Units.val_mul, Units.val_pow_eq_pow_val, ← d.gen_val, ZMod.natCast_zmod_val]
  rw [decryptDesc, dite_eq_left_of_eq_true (eq_true (by rwa [ofBits_encNat])), hc_eq]
  exact dec_enc d.property.validKey hm (ZMod.unitOfCoprime r' hr')

/-! ### Higher-residuosity reduction to IND-CPA -/

/-- Explicit uniform strict PPT higher-residuosity distinguisher built from an IND-CPA adversary
`A` and fixed challenge bit `bit`. -/
@[expose] noncomputable def hrDistinguisher (A : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ)
    (input : (ℕ × ℕ × ℕ) × ℕ) : ProbComp Bool := do
  let ((modulus, sigma, genVal), challenge) := input
  let pk := encPK (modulus, sigma, genVal)
  let choice ← A.choose n pk
  if validMessages n pk (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
    let m := if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
    let ct := encNat (powMod modulus genVal m * challenge % modulus)
    A.guess n (Encryption.ChoiceOut.state choice) ct
  else
    return false

private theorem computableInPolyTime_hrPK :
    ComputableInPolyTime (fun input : ℕ × (ℕ × ℕ × ℕ) × ℕ => (input.1, encPK input.2.1))
      encHigherResiduosityInput (encProd encUnary encBits) := by
  have h1 := ComputableInPolyTime.fst encUnary (encProd encPK encNat)
  have hpk := (ComputableInPolyTime.snd encUnary (encProd encPK encNat)).fst'.encoding_comp
  exact h1.prod hpk

private theorem computableInPolyTime_hrValidMessages :
    ComputableInPolyTime
      (fun x : (ℕ × (ℕ × ℕ × ℕ) × ℕ) × Encryption.ChoiceOut ℕ =>
        validMessages x.1.1 (encPK x.1.2.1)
          (Encryption.ChoiceOut.msg₀ x.2) (Encryption.ChoiceOut.msg₁ x.2))
      (encProd encHigherResiduosityInput (Encryption.encChoiceOut encNat)) encBool := by
  have heq : (fun x : (ℕ × (ℕ × ℕ × ℕ) × ℕ) × Encryption.ChoiceOut ℕ =>
      validMessages x.1.1 (encPK x.1.2.1)
        (Encryption.ChoiceOut.msg₀ x.2) (Encryption.ChoiceOut.msg₁ x.2)) =
      fun x => decide (x.2.1.1 < x.1.2.1.2.1) && decide (x.2.1.2 < x.1.2.1.2.1) :=
    funext fun x => by
      simp only [validMessages]
      rw [pkSigma_encPK x.1.2.1.1 x.1.2.1.2.1 x.1.2.1.2.2, Bool.decide_and]
  rw [heq]
  have hx := ComputableInPolyTime.snd encHigherResiduosityInput (Encryption.encChoiceOut encNat)
  have hm₀ := hx.fst'.fst'
  have hm₁ := hx.fst'.snd'
  have hσ := (ComputableInPolyTime.fst encHigherResiduosityInput
    (Encryption.encChoiceOut encNat)).snd'.fst'.snd'.fst'
  have hcheck : ∀ {p q : (ℕ × (ℕ × ℕ × ℕ) × ℕ) × Encryption.ChoiceOut ℕ → Bool},
      ComputableInPolyTime p (encProd encHigherResiduosityInput (Encryption.encChoiceOut encNat))
        encBool →
      ComputableInPolyTime q (encProd encHigherResiduosityInput (Encryption.encChoiceOut encNat))
        encBool →
      ComputableInPolyTime (fun x => p x && q x)
        (encProd encHigherResiduosityInput (Encryption.encChoiceOut encNat)) encBool :=
    fun hp hq => by fun_prop
  exact hcheck (ComputableInPolyTime.binary_lt' hm₀ hσ)
    (ComputableInPolyTime.binary_lt' hm₁ hσ)

/-- `hrDistinguisher A bit` is uniform strict PPT whenever `A` is uniform strict PPT over
`encNat`. -/
theorem isPPTOn_hrDistinguisher {A : Encryption.AdversaryOf ℕ} (hA : A.IsPPT encNat)
    (bit : Bool) :
    IsPPTOn encHigherResiduosityInput encBool
      (fun input => hrDistinguisher A bit input.1 input.2) := by
  unfold hrDistinguisher
  have hchoose : IsPPTOn encHigherResiduosityInput (Encryption.encChoiceOut encNat)
      (fun input => A.choose input.1 (encPK input.2.1)) :=
    IsPPTOn.preprocess hA.choose.on computableInPolyTime_hrPK
  refine hchoose.bind_with ?_
  let B := encProd encHigherResiduosityInput (Encryption.encChoiceOut encNat)
  have hin := ComputableInPolyTime.fst encHigherResiduosityInput (Encryption.encChoiceOut encNat)
  have hch := ComputableInPolyTime.snd encHigherResiduosityInput (Encryption.encChoiceOut encNat)
  have hN : ComputableInPolyTime (fun x => x.1.2.1.1) B encNat := hin.snd'.fst'.fst'
  have hg : ComputableInPolyTime (fun x => x.1.2.1.2.2) B encNat := hin.snd'.fst'.snd'.snd'
  have hy : ComputableInPolyTime (fun x => x.1.2.2) B encNat := hin.snd'.snd'
  have hm : ComputableInPolyTime (fun x =>
      if bit then Encryption.ChoiceOut.msg₁ x.2 else Encryption.ChoiceOut.msg₀ x.2) B encNat := by
    cases bit
    · simpa using hch.fst'.fst'
    · simpa using hch.fst'.snd'
  have hct : ComputableInPolyTime
      (fun x => encNat (powMod x.1.2.1.1 x.1.2.1.2.2
        (if bit then Encryption.ChoiceOut.msg₁ x.2 else Encryption.ChoiceOut.msg₀ x.2) *
          x.1.2.2 % x.1.2.1.1)) B encBits :=
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' (computableInPolyTime_powMod hN hg hm) hy)
      hN).encoding_comp
  have hguess : IsPPTOn B encBool
      (fun x => A.guess x.1.1 (Encryption.ChoiceOut.state x.2) (encNat (powMod x.1.2.1.1
        x.1.2.1.2.2 (if bit then Encryption.ChoiceOut.msg₁ x.2 else Encryption.ChoiceOut.msg₀ x.2) *
          x.1.2.2 % x.1.2.1.1))) :=
    IsPPTOn.preprocess hA.guess ((hin.fst').prod (hch.snd'.prod hct))
  exact hguess.cond computableInPolyTime_hrValidMessages (ComputableInPolyTime.const false).isPPTOn

private theorem mod_eq_mod_of_zmod_eq {M a b : ℕ}
    (h : (a : ZMod M) = (b : ZMod M)) : a % M = b % M := by
  rw [← ZMod.val_natCast (n := M) a, ← ZMod.val_natCast (n := M) b, h]

private theorem ciphertext_val_coe_unit (d : KeyDesc) (m : ℕ) (u : (ZMod d.modulus)ˣ) :
    ciphertext d.modulus d.sigma d.gVal m (unitOrOne d.modulus (u : ZMod d.modulus).val) =
      powMod d.modulus d.gVal m * (u ^ d.sigma : (ZMod d.modulus)ˣ).val.val % d.modulus := by
  simp only [unitOrOne_val_coe_unit, ciphertext, powMod_of_ne_zero (NeZero.ne _)]
  have hlt1 : d.gVal ^ m % d.modulus * ((u : ZMod d.modulus).val ^ d.sigma % d.modulus) %
      d.modulus < d.modulus := Nat.mod_lt _ (by have := d.one_lt_modulus; omega)
  have hlt2 : d.gVal ^ m % d.modulus * (u ^ d.sigma : (ZMod d.modulus)ˣ).val.val %
      d.modulus < d.modulus := Nat.mod_lt _ (by have := d.one_lt_modulus; omega)
  rw [← Nat.mod_eq_of_lt hlt1, ← Nat.mod_eq_of_lt hlt2]
  exact mod_eq_mod_of_zmod_eq (by
    simp only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val,
      Units.val_pow_eq_pow_val])

/-- At a key descriptor `d` with primes of at least `n` bits, replacing `encrypt` by the real
higher-residuosity challenge `u ^ d.sigma` changes `A`'s output advantage by at most `5 / 2 ^ n`.
-/
theorem advantage_encrypt_hrReal_le (d : KeyDesc) (A : Encryption.AdversaryOf ℕ) (bit : Bool)
    {n : ℕ} (hpn : n ≤ d.p.size) (hqn : n ≤ d.q.size) :
    Game.advantage
      (do
        let choice ← ProbComp.eval (A.choose n (encPK (d.modulus, d.sigma, d.gVal)))
        if validMessages n (encPK (d.modulus, d.sigma, d.gVal))
            (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
          let ct ← ProbComp.eval (encrypt n (encPK (d.modulus, d.sigma, d.gVal))
            (if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice))
          ProbComp.eval (A.guess n (Encryption.ChoiceOut.state choice) ct)
        else
          pure false)
      (ProbComp.eval (hrRealExperiment d fun y =>
        hrDistinguisher A bit n ((d.modulus, d.sigma, d.gVal), (y : ZMod d.modulus).val))) ≤
      5 / 2 ^ n := by
  have hk := d.property.validKey
  set pk := encPK (d.modulus, d.sigma, d.gVal)
  let cont : ℕ → Game := fun r => do
    let choice ← ProbComp.eval (A.choose n pk)
    if validMessages n pk (Encryption.ChoiceOut.msg₀ choice)
        (Encryption.ChoiceOut.msg₁ choice) then
      let m := if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
      let ct := encNat (ciphertext d.modulus d.sigma d.gVal m (unitOrOne d.modulus r))
      ProbComp.eval (A.guess n (Encryption.ChoiceOut.state choice) ct)
    else
      pure false
  have hlhs : (do
      let choice ← ProbComp.eval (A.choose n pk)
      if validMessages n pk (Encryption.ChoiceOut.msg₀ choice)
          (Encryption.ChoiceOut.msg₁ choice) then
        let ct ← ProbComp.eval (encrypt n pk
          (if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice))
        ProbComp.eval (A.guess n (Encryption.ChoiceOut.state choice) ct)
      else
        pure false) =
      (ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.modulus).length) d.modulus)).bind
        cont := by
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, pk, cont]
    rw [PMF.bind_comm (ProbComp.eval
      (ProbComp.sampleModNat (n + (encNat d.modulus).length) d.modulus))]
    refine congr_arg _ (funext fun choice => ?_)
    by_cases hv : validMessages n (encPK (d.modulus, d.sigma, d.gVal))
        (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice)
    · simp only [hv, ↓reduceIte, encrypt, pkModulus_encPK, pkSigma_encPK, pkGen_encPK,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    · simp only [eq_false hv, ↓reduceIte, PMF.bind_const]
  have hrhs : ProbComp.eval (hrRealExperiment d fun y =>
        hrDistinguisher A bit n ((d.modulus, d.sigma, d.gVal), (y : ZMod d.modulus).val)) =
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind (fun u => cont (u : ZMod d.modulus).val) := by
    unfold hrRealExperiment hrDistinguisher
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, apply_ite ProbComp.eval, pk, cont]
    refine congr_arg _ (funext fun u => congr_arg _ (funext fun choice => ?_))
    by_cases hv : validMessages n (encPK (d.modulus, d.sigma, d.gVal))
        (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice)
    · simp only [hv, ↓reduceIte, ciphertext_val_coe_unit]
    · simp only [eq_false hv, ↓reduceIte]
  rw [hlhs, hrhs]
  exact Game.advantage_sampleModNat_units_le hk.p_prime hk.q_prime hk.p_ne_q hpn hqn cont

/-- For any key generator whose supported primes all have at least `n` bits, `Encryption.gameOn`
differs from `higherResiduosityRealGame` with `hrDistinguisher A bit` by at most `5 / 2 ^ n`. -/
theorem advantage_gameOn_hrRealGame_le (gen : ℕ → ProbComp KeyDesc)
    (A : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size) :
    Game.advantage (ProbComp.eval (Encryption.gameOn validMessages (keyGen gen) encrypt A bit n))
      (higherResiduosityRealGame (fun k => ProbComp.eval (gen k))
        (hrDistinguisher A bit) n) ≤ 5 / 2 ^ n := by
  have heval_game : ProbComp.eval (Encryption.gameOn validMessages (keyGen gen) encrypt A bit n) =
      (ProbComp.eval (gen n)).bind (fun d => do
        let choice ← ProbComp.eval (A.choose n (encPK (d.modulus, d.sigma, d.gVal)))
        if validMessages n (encPK (d.modulus, d.sigma, d.gVal))
            (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
          let ct ← ProbComp.eval (encrypt n (encPK (d.modulus, d.sigma, d.gVal))
            (if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice))
          ProbComp.eval (A.guess n (Encryption.ChoiceOut.state choice) ct)
        else
          pure false) := by
    rw [Encryption.eval_gameOn]
    simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind]
    congr 1
    ext d
    have hfst : (PMF.pure (encPK (d.modulus, d.sigma, d.gVal), encKeyDesc d)).map Prod.fst =
        PMF.pure (encPK (d.modulus, d.sigma, d.gVal)) := PMF.ext fun _ => by simp
    rw [hfst, PMF.pure_bind]
  rw [heval_game]
  unfold higherResiduosityRealGame Game.withSetup
  exact Game.advantage_bind_le_of_support _ _ _ fun d hd =>
    advantage_encrypt_hrReal_le d A bit (hsize d hd).1 (hsize d hd).2

/-- In the random higher-residuosity game, multiplying a uniform unit `y` by `d.gen ^ m` yields a
uniform unit independent of `m`, so `hrDistinguisher A false` and `hrDistinguisher A true` have the
exact same output distribution. -/
theorem hrRandomGame_hrDistinguisher_false_eq_true (setup : ℕ → PMF KeyDesc)
    (A : Encryption.AdversaryOf ℕ) (n : ℕ) :
    higherResiduosityRandomGame setup (hrDistinguisher A false) n =
      higherResiduosityRandomGame setup (hrDistinguisher A true) n := by
  unfold higherResiduosityRandomGame Game.withSetup hrRandomExperiment hrDistinguisher
  refine congr_arg _ (funext fun d => ?_)
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, apply_ite ProbComp.eval]
  rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformOfFintype (ZMod d.modulus)ˣ)]
  refine congr_arg _ (funext fun choice => ?_)
  by_cases hv : validMessages n (encPK (d.modulus, d.sigma, d.gVal))
      (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice)
  · simp only [hv, ↓reduceIte]
    have hmul : ∀ m : ℕ, ((PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun y =>
        ProbComp.eval (A.guess n (Encryption.ChoiceOut.state choice)
          (encNat (powMod d.modulus d.gVal m * (y : ZMod d.modulus).val % d.modulus)))) =
        (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun z =>
          ProbComp.eval (A.guess n (Encryption.ChoiceOut.state choice)
            (encNat (z : ZMod d.modulus).val)) := by
      intro m
      have hterm : ∀ y : (ZMod d.modulus)ˣ,
          powMod d.modulus d.gVal m * (y : ZMod d.modulus).val % d.modulus =
            ((d.gen ^ m * y : (ZMod d.modulus)ˣ) : ZMod d.modulus).val := fun y => by
        rw [powMod_of_ne_zero (NeZero.ne _)]
        have hlt : d.gVal ^ m % d.modulus * (y : ZMod d.modulus).val % d.modulus < d.modulus :=
          Nat.mod_lt _ (by have := d.one_lt_modulus; omega)
        have hlt2 : ((d.gen ^ m * y : (ZMod d.modulus)ˣ) : ZMod d.modulus).val < d.modulus :=
          ZMod.val_lt _
        rw [← Nat.mod_eq_of_lt hlt, ← Nat.mod_eq_of_lt hlt2]
        exact mod_eq_mod_of_zmod_eq (by
          simp only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val,
            Units.val_mul, Units.val_pow_eq_pow_val, ← d.gen_val])
      simp_rw [hterm]
      change ((PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind
          ((fun z : (ZMod d.modulus)ˣ => ProbComp.eval
            (A.guess n (Encryption.ChoiceOut.state choice) (encNat (z : ZMod d.modulus).val))) ∘
            ⇑(Equiv.mulLeft (d.gen ^ m)))) = _
      rw [← PMF.bind_map (PMF.uniformOfFintype (ZMod d.modulus)ˣ) (Equiv.mulLeft (d.gen ^ m)),
        PMF.uniformOfFintype_map_equiv (Equiv.mulLeft (d.gen ^ m))]
    rw [hmul, hmul]
  · simp only [eq_false hv, ↓reduceIte, PMF.bind_const]

/-- Computational IND-CPA security of Naccache–Stern encryption under `HigherResiduosityHard` when
both key primes have at least `n` bits for all sufficiently large `n`. -/
theorem HigherResiduosityHard.indcpaOn {gen : ℕ → ProbComp KeyDesc}
    (hhr : HigherResiduosityHard (fun n => ProbComp.eval (gen n)))
    (hsize : ∀ᶠ n in Filter.atTop,
      ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size) :
    Encryption.INDCPAOn validMessages encNat (keyGen gen) encrypt := by
  intro A hA
  have hadv0 := hhr (hrDistinguisher A false) (isPPTOn_hrDistinguisher hA false)
  have hadv1 := hhr (hrDistinguisher A true) (isPPTOn_hrDistinguisher hA true)
  have hdec : Negligible (fun n : ℕ => (5 : ℝ≥0) / 2 ^ n) := by
    simpa only [div_eq_mul_inv] using negligible_inv_two_pow.const_mul 5
  have hsum : Negligible (fun n : ℕ =>
      5 / 2 ^ n +
        (Game.advantage
            (higherResiduosityRealGame (fun k => ProbComp.eval (gen k))
              (hrDistinguisher A false) n)
            (higherResiduosityRandomGame (fun k => ProbComp.eval (gen k))
              (hrDistinguisher A false) n) +
          Game.advantage
            (higherResiduosityRealGame (fun k => ProbComp.eval (gen k))
              (hrDistinguisher A true) n)
            (higherResiduosityRandomGame (fun k => ProbComp.eval (gen k))
              (hrDistinguisher A true) n)) +
        5 / 2 ^ n) :=
    (hdec.add (hadv0.add hadv1)).add hdec
  refine negligible_of_eventually_le hsum ?_
  filter_upwards [hsize] with n hn
  have hM : Game.advantage
      (higherResiduosityRealGame (fun k => ProbComp.eval (gen k)) (hrDistinguisher A false) n)
      (higherResiduosityRealGame (fun k => ProbComp.eval (gen k)) (hrDistinguisher A true) n) ≤
      Game.advantage
        (higherResiduosityRealGame (fun k => ProbComp.eval (gen k)) (hrDistinguisher A false) n)
        (higherResiduosityRandomGame (fun k => ProbComp.eval (gen k))
          (hrDistinguisher A false) n) +
      Game.advantage
        (higherResiduosityRealGame (fun k => ProbComp.eval (gen k)) (hrDistinguisher A true) n)
        (higherResiduosityRandomGame (fun k => ProbComp.eval (gen k))
          (hrDistinguisher A true) n) := by
    refine (Game.advantage_triangle _
      (higherResiduosityRandomGame (fun k => ProbComp.eval (gen k))
        (hrDistinguisher A false) n) _).trans_eq ?_
    rw [hrRandomGame_hrDistinguisher_false_eq_true, Game.advantage_comm
      (higherResiduosityRandomGame _ (hrDistinguisher A true) n)]
  exact (Game.advantage_four_hop_le
    (advantage_gameOn_hrRealGame_le gen A false n hn)
    (advantage_gameOn_hrRealGame_le gen A true n hn)).trans (by gcongr)

end Cslib.Crypto.NaccacheStern
