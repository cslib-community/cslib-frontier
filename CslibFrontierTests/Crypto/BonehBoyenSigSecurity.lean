/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Crypto.Computational.BonehBoyenSig.Security
import CslibFrontier.Crypto.Computational.DiffieHellman.ModPoly
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# Tests and nonvacuity witness for Weak Boneh–Boyen `WeakCMA` security

Private tests for `CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH`,
`CslibFrontier.Crypto.Computational.BonehBoyenSig.Security`, and ordinary-import exposure
for `CslibFrontier.Crypto.Computational.DiffieHellman.ModPoly`:

* `inputReadingForger`, `inputReadingForger_isPPT`, and `qsdhAdversary_inputReadingForger_isPPT`:
  checked non-trivial input-reading `WeakForger.IsPPT` witness and `qsdhAdversary` reduction
  efficiency instantiation (`#11067`).
* `not_qsdhHard_const`: nonvacuity of `Cslib.Crypto.BonehBoyenSig.QSDHHard` against fixed group
  descriptors.
* Ordinary-import exposure checks for `PrimeOrderGroupFamily.polyMulLinear`, `evalPowers`,
  `evalPowers_nil`, and `length_evalPowers_le` (`#14393`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BonehBoyenSigSecurity

open Cslib Cslib.Crypto Cslib.Crypto.BonehBoyenSig Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Non-trivial input-reading `WeakForger.IsPPT` witness -/

/-- Non-trivial input-reading `WeakForger`: `commit` reads both `(n, d)` into its chosen message
list and serialized descriptor state, and `forge` reads `(n, pk, sigs, st)` to form both outputs. -/
private def inputReadingForger (P : PairingGroupFamily) : WeakForger P where
  State := List Bool
  encState := encBits
  commit n d := pure ([P.G₀.order d % (n + 1), 1], P.G₀.encDesc d)
  forge n pk sigs st :=
    pure (sigs.length + pk.uWord.length + st.length + n, sigs.getD 0 [] ++ pk.g₀Word)

private theorem inputReadingForger_isPPT (P : PairingGroupFamily) :
    (inputReadingForger P).IsPPT := by
  refine ⟨?_, ?_⟩
  · let encIn := encProd encUnary P.G₀.encDesc
    have hn := ComputableInPolyTime.fst encUnary P.G₀.encDesc
    have hd := ComputableInPolyTime.snd encUnary P.G₀.encDesc
    have hmod := ComputableInPolyTime.binary_mod' (P.G₀.computableInPolyTime_order_comp hd)
      (ComputableInPolyTime.unary_to_binary.comp (hn.unary_add' (.const 1)))
    have hmsgs : ComputableInPolyTime
        (fun x : ℕ × P.G₀.Desc => ([P.G₀.order x.2 % (x.1 + 1), 1] : List ℕ))
        encIn (encList encNat) :=
      hmod.cons' (.const [1])
    exact (hmsgs.prod hd.encoding_comp).isPPTOn
  · let encIn := encProd encUnary (encProd (encPublicKey P) (encProd (encList encBits) encBits))
    have hid := ComputableInPolyTime.id' (encIn := encIn)
    have hpk := hid.snd'.fst'
    have hsigs := hid.snd'.snd'.fst'
    have hst := hid.snd'.snd'.snd'
    have hlenSigs := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length encBits).comp hsigs)
    have hlenU := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length encBool (encL := encBits)).comp
        (encPublicKey_uWord_polyTime P hpk))
    have hlenSt := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length encBool (encL := encBits)).comp hst)
    have hnBin := ComputableInPolyTime.unary_to_binary.comp hid.fst'
    have hnum := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add' hlenSigs hlenU) hlenSt) hnBin
    have hword := ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.listGetDWithInput hsigs (.const 0) [])
      (encPublicKey_g₀Word_polyTime P hpk)
    exact (hnum.prod hword).isPPTOn

private theorem qsdhAdversary_inputReadingForger_isPPT (P : PairingGroupFamily) :
    QSDHAdversary.IsPPT (qsdhAdversary P (fun n => n + 2) (inputReadingForger P)) :=
  isPPT_qsdhAdversary P (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (.const 2))
    (inputReadingForger_isPPT P)

/-! ### Nonvacuity of `BonehBoyenSig.QSDHHard` -/

/-- Constant guessing adversary for `q`-SDH: outputs `c = 0` and `g₀`. This succeeds whenever
the secret exponent satisfies `x = 1`, i.e. with probability `1 / q`. -/
private def guessGen (P : PairingGroupFamily) : QSDHAdversary P :=
  fun _ inp => pure (0, P.G₀.encode inp.desc (P.G₀.generator inp.desc))

private theorem guessGen_isPPT (P : PairingGroupFamily) : (guessGen P).IsPPT := by
  have hd := encQSDHInput_desc_polyTime P
    (ComputableInPolyTime.snd encUnary (encQSDHInput P))
  exact ((ComputableInPolyTime.const 0).prod
    (P.G₀.computableInPolyTime_encode_generator hd)).isPPTOn

private theorem succProbability_qsdhGame_guessGen (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (d : P.G₀.Desc) (n : ℕ) :
    Game.succProbability (qsdhGame P deg (fun _ => PMF.pure d) (guessGen P) n) =
      (P.G₀.order d : ℝ≥0)⁻¹ := by
  simp only [qsdhGame, guessGen, ProbComp.eval_pure, pmf_norm, PMF.pure_bind]
  have heq : ∀ x : ZMod (P.G₀.order d),
      (x + ((0 : ℕ) : ZMod (P.G₀.order d)) ≠ 0 ∧
        P.G₀.encode d (P.G₀.generator d) =
          P.G₀.encode d ((x + ((0 : ℕ) : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d)) ↔
      x = 1 := by
    intro x
    constructor
    · rintro ⟨hx0, henc⟩
      have hg := P.G₀.encode_injective d henc
      have h1 : (1 : ZMod (P.G₀.order d)) • P.G₀.generator d =
          (x + 0)⁻¹ • P.G₀.generator d := by
        simpa only [one_smul, Nat.cast_zero] using hg
      have hsc := P.G₀.smul_generator_injective d h1
      have hx0' : x ≠ 0 := by simpa only [Nat.cast_zero, add_zero] using hx0
      have hmul := congrArg (· * x) hsc
      simpa only [one_mul, add_zero, inv_mul_cancel₀ hx0'] using hmul
    · rintro rfl
      rw [Nat.cast_zero, add_zero, inv_one, one_smul]
      exact ⟨one_ne_zero, rfl⟩
  simp only [heq]
  rw [Game.succProbability, Cslib.Probability.PMF.bind_pure_decide_eq_apply_true',
    PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- **`QSDHHard` fails for every fixed pairing group**, since `guessGen` succeeds with constant
probability `1 / q`. -/
private theorem not_qsdhHard_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ QSDHHard P (fun _ => PMF.pure d) := by
  intro hQSDH
  have hneg := hQSDH (fun _ => 0) (PolynomiallyBounded.const 0) (guessGen P) (guessGen_isPPT P)
  simp only [succProbability_qsdhGame_guessGen] at hneg
  exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero)) hneg

/-! ### External-module exposure witnesses (`#14373`, `#14392`, `#14393`) -/

private example :
    PrimeOrderGroupFamily.polyMulLinear 5 2 [] = [0] ∧
      PrimeOrderGroupFamily.polyMulLinear 5 2 [1, 3] = [2, 2, 3] := by
  decide

open CslibFrontierTests.Crypto.PrimeFieldGroups in
private example :
    let d5 : PrimeDesc := ⟨5, by decide⟩
    let pWords := [primeFields.encode d5 (2 : ZMod 5)]
    primeFields.evalPowers 0 d5 [] pWords = primeFields.encode d5 0 ∧
      (primeFields.evalPowers 0 d5 [] pWords).length ≤
        max (primeFields.encode d5 0).length 0 ∧
      primeFields.evalPowers 1 d5 [2] pWords = [] ∧
      (primeFields.evalPowers 1 d5 [2] pWords).length ≤
        max (primeFields.encode d5 0).length 1 := by
  refine ⟨PrimeOrderGroupFamily.evalPowers_nil _ 0 _ _,
    PrimeOrderGroupFamily.length_evalPowers_le _ 0 _ [] _, ?_,
    PrimeOrderGroupFamily.length_evalPowers_le _ 1 _ [2] _⟩
  unfold PrimeOrderGroupFamily.evalPowers
  rw [List.zip_cons_cons, List.foldl_cons, List.zip_nil_left, List.foldl_nil,
    PrimeOrderGroupFamily.smul_encode, PrimeOrderGroupFamily.add_encode]
  decide

private example :
    polyProd 2 1 [0, 1] =
      PrimeOrderGroupFamily.polyMulLinear 2 1 (PrimeOrderGroupFamily.polyMulLinear 2 0 [1]) := rfl

private example : polyDivLinear 2 1 [0, 1, 1] = ([0, 1, 0], 0) := rfl

private example (P : PairingGroupFamily) (d : P.G₀.Desc) (α x : ℕ) :
    weakKeyGenPair P d α x =
      (⟨d, P.G₀.smul (d, α, P.G₀.encode d (P.G₀.generator d)),
        P.G₁.smul (d, x, P.G₁.encode d (P.G₁.generator d))⟩, ⟨d, α, x⟩) := rfl

private example (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    weakKeyGen P n d =
      (do
        let α ← P.G₀.sampleNonzeroExp n d
        let x ← P.G₀.sampleExp n d
        return weakKeyGenPair P d α x) := rfl

private example (P : DecodablePairingGroupFamily) (pk : PublicKey P.toPairingGroupFamily)
    (m : ℕ) (σWord : List Bool) (hbad : P.isElem₀ (pk.desc, pk.g₀Word) = false) :
    weakVerifyWord P pk m σWord = false := by
  simp [weakVerifyWord, hbad]

private example (P : PairingGroupFamily) (sk : SecretKey P) (m : ℕ) :
    weakSignWord P sk m =
      let q := P.G₀.order sk.desc
      let denom := (sk.xNat + m) % q
      if denom = 0 then P.G₀.encode sk.desc 0
      else
        let inv := BinaryGcd.modInv denom q
        P.G₀.smul (sk.desc, (inv * sk.αNat) % q,
          P.G₀.encode sk.desc (P.G₀.generator sk.desc)) := rfl

private example (P : PairingGroupFamily) (deg : ℕ → ℕ) (A : WeakForger P) (n : ℕ)
    (inp : QSDHInput P) (msgs : List ℕ) (st : A.State)
    (hcommit : A.commit n inp.desc = pure (msgs, st)) (hlt : deg n < msgs.length) :
    ProbComp.eval (qsdhAdversary P deg A n inp) = PMF.pure (0, []) := by
  simp only [qsdhAdversary, hcommit, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hlt,
    ↓reduceIte]

end CslibFrontierTests.Crypto.BonehBoyenSigSecurity
