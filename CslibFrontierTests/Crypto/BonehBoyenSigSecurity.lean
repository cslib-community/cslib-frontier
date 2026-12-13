/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.BonehBoyenSig.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.Pairing

/-!
# Tests and nonvacuity witness for Weak and Full Boneh–Boyen concrete and asymptotic security

Private tests for `CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH`,
`CslibFrontier.Crypto.Computational.BonehBoyenSig.Security`,
`CslibFrontier.Crypto.Computational.BonehBoyenSig.Concrete`, and ordinary-import exposure
for `CslibFrontier.Crypto.Computational.DiffieHellman.ModPoly`:

* `inputReadingForger`, `inputReadingForger_isPPT`, and `qsdhAdversary_inputReadingForger_isPPT`:
  checked non-trivial input-reading `WeakForger.IsPPT` witness and `qsdhAdversary` reduction
  efficiency instantiation (`#11067`), plus concrete input-reading witnesses for
  `WithinQSDHControl`, `WithinWeakControlResources`, and `WithinFullControlResources`.
* `not_qsdhHard_const` and concrete `primeDecodablePairing` / `primePairing` refutations: nonvacuity
  against fixed group descriptors and `WithinQSDHControl` / `WithinWeakControlResources` /
  `WithinFullControlResources` finite-control predicates via `0`-query exponent decoding.
* Ordinary-import exposure checks for `PrimeOrderGroupFamily.polyMulLinear` and
  `PrimeOrderGroupFamily.evalPowers` (`#14393`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BonehBoyenSigSecurity

open Cslib Cslib.Crypto Cslib.Crypto.BonehBoyenSig Cslib.Probability Probability.ControlTime
  Turing.MultiTapeTM
open scoped ENNReal NNReal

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

/-- **`QSDHHard` fails for every fixed pairing group**, since `qsdhGuessGen` succeeds with constant
probability `1 / q`. -/
private theorem not_qsdhHard_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ QSDHHard P (fun _ => PMF.pure d) := by
  intro hQSDH
  have hneg := hQSDH (fun _ => 0) (PolynomiallyBounded.const 0) (qsdhGuessGen P)
    (isPPT_qsdhGuessGen P)
  have hprob : ∀ n, Game.succProbability
      (qsdhGame P (fun _ => 0) (fun _ => PMF.pure d) (qsdhGuessGen P) n) =
      (P.G₀.order d : ℝ≥0)⁻¹ := fun n => by
    rw [Game.succProbability, qsdhGame_qsdhGuessGen_apply_true]
    simp [ENNReal.toNNReal_inv]
  simp only [hprob] at hneg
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
      primeFields.evalPowers 1 d5 [2] pWords = [] := by
  refine ⟨rfl, ?_⟩
  unfold PrimeOrderGroupFamily.evalPowers
  rw [List.zip_cons_cons, List.map_cons, PrimeOrderGroupFamily.cappedAddFold_cons,
    List.zip_nil_left, List.map_nil, PrimeOrderGroupFamily.cappedAddFold_nil,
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

/-! ### Concrete `Within*Control*` witnesses, `< 1` regime criteria, and refutations (`#4088`) -/

/-- Non-trivial input-reading `FullForger`: reads `(n, pk)`, queries the signing oracle once on
`encNat (P.G₀.order pk.desc % (n + 1))`, and forms its candidate forgery from `(n, pk, raw)`. -/
private def inputReadingFullForger (P : PairingGroupFamily) : FullForger P :=
  fun n pk => do
    let reply ← List.take (pk.g₀Word.length + 1) <$>
      ProbOracleComp.query ((), encNat (P.G₀.order pk.desc % (n + 1)))
    return (n + pk.uWord.length, ⟨reply, pk.vWord.length⟩)

private theorem inputReadingFullForger_isPPT (P : PairingGroupFamily) :
    (inputReadingFullForger P).IsPPT := by
  rw [FullForger.IsPPT]
  realize_ppt [inputReadingFullForger]

private theorem isQueryBounded_inputReadingFullForger (P : PairingGroupFamily) (n : ℕ)
    (pk : FullPublicKeyWord P) :
    (inputReadingFullForger P n pk).IsQueryBounded 1 := by
  unfold inputReadingFullForger
  refine OracleComp.IsCostBounded.bind ?_ fun _ => OracleComp.IsCostBounded.pure _ 0
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (OracleComp.IsCostBounded.query (Sum.inr ((), encNat (P.G₀.order pk.desc % (n + 1)))))

-- Concrete input-reading non-vacuity witnesses for `WithinQSDHControl`,
-- `WithinWeakControlResources`, and `WithinFullControlResources`.
private example (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) :
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinQSDHControl P.toPairingGroupFamily n B
        (qsdhAdversary P.toPairingGroupFamily (fun n => n + 2)
          (inputReadingForger P.toPairingGroupFamily))) ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinWeakControlResources P.toPairingGroupFamily (fun n => n + 2) setup n B
        (inputReadingForger P.toPairingGroupFamily)) ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinFullControlResources P (fun _ => 1) setup n B
        (inputReadingFullForger P.toPairingGroupFamily)) := by
  obtain ⟨Bw, hBw, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn
      (qsdhAdversary_inputReadingForger_isPPT P.toPairingGroupFamily)
  obtain ⟨Bf, hBf, hf⟩ := exists_withinQSDHControl_fullTypeQSDHAdversary P
    (ComputableInPolyTime.const 1) (inputReadingFullForger_isPPT P.toPairingGroupFamily)
  refine ⟨⟨Bw, hBw, hw⟩, ⟨Bw, hBw, fun n => ⟨fun d _ res hres => ?_, hw n⟩⟩,
    ⟨Bf, hBf, fun n => ⟨fun d _ pk =>
      isQueryBounded_inputReadingFullForger P.toPairingGroupFamily n _, (hf n).1, (hf n).2⟩⟩⟩
  simp only [inputReadingForger, ProbComp.eval_pure, PMF.support_pure] at hres
  rcases Set.mem_singleton_iff.mp hres with rfl
  simp

private example : weakCmaConcreteSlack 2 < 1 ∧ fullCmaConcreteSlack 1 ((10 : ℝ≥0)⁻¹) 5 < 1 :=
  ⟨weakCmaConcreteSlack_lt_one le_rfl, fullCmaConcreteSlack_lt_one le_rfl (by decide) (by decide)⟩

open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups in
private def primeDecodeG1Exp : PrimeDesc × List Bool → ℕ :=
  fun p => ofBits p.2

open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups in
private theorem computableInPolyTime_primeDecodeG1Exp :
    ComputableInPolyTime primeDecodeG1Exp (encProd encPrime encBits) encNat := by
  unfold primeDecodeG1Exp
  exact Decoder.nat.computableInPolyTime.comp (ComputableInPolyTime.snd encPrime encBits)

open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups in
private theorem primeDecodeG1Exp_spec (d : PrimeDesc)
    (s : ZMod (primeDecodablePairing.G₀.order d)) :
    (primeDecodeG1Exp (d, primeDecodablePairing.G₁.encode d
        (s • primeDecodablePairing.G₁.generator d)) :
      ZMod (primeDecodablePairing.G₀.order d)) = s := by
  have : NeZero d.val := ⟨d.property.ne_zero⟩
  simp only [primeDecodeG1Exp, primeDecodablePairing, DecodablePairingGroupFamily.ofDecodable,
    primeDecodableFields, primeFields, PrimeOrderGroupFamily.self, smul_eq_mul, mul_one,
    ofBits_bits, ZMod.natCast_zmod_val]

open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups in
-- Concrete finite-control refutations and asymptotic impossibility on `primeDecodablePairing`.
private example (deg : ℕ → ℕ) (setup : ℕ → PMF PrimeDesc) :
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.SuccWithin (qsdhGame primeDecodablePairing.toPairingGroupFamily deg
          (fun _ => PMF.pure d7))
        (WithinQSDHControl primeDecodablePairing.toPairingGroupFamily)
        (fun _ _ => (8 : ℝ≥0)⁻¹)) ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.SuccWithin (weakCmaGame primeDecodablePairing setup)
        (WithinWeakControlResources primeDecodablePairing.toPairingGroupFamily (fun _ => 0) setup)
        (fun _ _ => (1 : ℝ≥0) / 2)) ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.SuccWithin (fullEufCmaWordGame primeDecodablePairing setup)
        (WithinFullControlResources primeDecodablePairing (fun _ => 0) setup)
        (fun _ _ => (1 : ℝ≥0) / 2)) ∧
    ¬ QSDHHard primeDecodablePairing.toPairingGroupFamily setup ∧
    ¬ WeakCMA primeDecodablePairing setup ∧
    ¬ FullEUFCMA primeDecodablePairing setup := by
  obtain ⟨Bq, hBq, hq⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_qsdhGuessGen primeDecodablePairing.toPairingGroupFamily)
  obtain ⟨Bw, hBw, hw⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_qsdhAdversary primeDecodablePairing.toPairingGroupFamily (ComputableInPolyTime.const 0)
      (isPPT_weakZeroQueryDLogForger primeDecodablePairing.toPairingGroupFamily
        computableInPolyTime_primeDecodeG1Exp))
  obtain ⟨Bf, hBf, hf⟩ := exists_withinQSDHControl_fullTypeQSDHAdversary primeDecodablePairing
    (ComputableInPolyTime.const 0)
    (isPPT_fullZeroQueryDLogForger primeDecodablePairing.toPairingGroupFamily
      computableInPolyTime_primeDecodeG1Exp)
  refine ⟨⟨Bq, hBq, ?_⟩, ⟨Bw, hBw, ?_⟩, ⟨Bf, hBf, ?_⟩,
    not_qsdhHard_of_zeroQueryDLog primeDecodablePairing.toPairingGroupFamily setup
      computableInPolyTime_primeDecodeG1Exp primeDecodeG1Exp_spec,
    not_weakCma_of_zeroQueryDLog primeDecodablePairing setup
      computableInPolyTime_primeDecodeG1Exp primeDecodeG1Exp_spec,
    not_fullEufCma_of_zeroQueryDLog primeDecodablePairing setup
      computableInPolyTime_primeDecodeG1Exp primeDecodeG1Exp_spec⟩
  · refine not_qsdh_succWithin_of_guessGen primeDecodablePairing.toPairingGroupFamily deg
      (fun _ => PMF.pure d7) (n := 0) (r := Bq) (hq 0) ?_
    have hsum : (∑' d' : PrimeDesc, (PMF.pure d7) d' *
        ((primeDecodablePairing.G₀.order d' : ℝ≥0∞)⁻¹)).toNNReal = (7 : ℝ≥0)⁻¹ := by
      simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, d7]
    rw [hsum]
    norm_num
  · refine not_weakCma_succWithin_of_zeroQueryDLog primeDecodablePairing setup
      primeDecodeG1Exp_spec (n := 0) (r := Bw) ⟨fun d _ res hres => ?_, hw 0⟩ (by norm_num)
    simp only [weakZeroQueryDLogForger, ProbComp.eval_pure, PMF.support_pure] at hres
    rcases Set.mem_singleton_iff.mp hres with rfl
    simp
  · refine not_fullEufCma_succWithin_of_zeroQueryDLog primeDecodablePairing setup
      primeDecodeG1Exp_spec (n := 0) (r := Bf) ⟨fun d _ pk =>
        isQueryBounded_fullZeroQueryDLogForger primeDecodablePairing.toPairingGroupFamily
          primeDecodeG1Exp 0 _, (hf 0).1, (hf 0).2⟩ (by norm_num)

end CslibFrontierTests.Crypto.BonehBoyenSigSecurity
