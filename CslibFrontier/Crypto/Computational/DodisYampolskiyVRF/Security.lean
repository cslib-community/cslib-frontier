/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF
public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.QDBDHI
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.ModPoly
import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.ShiftedPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Randomized-Base Word-Level VRF and Pseudorandomness without Post-Challenge Queries

This module formalizes an **original** randomized-base word-level Verifiable Random Function
(`dyWordKeyGen`, `dyWordEvalWithProof`, `dyWordVerify`) over an asymmetric `PairingGroupFamily`,
certifies its polynomial-time / strict-PPT complexity, proves completeness and unconditional
word-level uniqueness via `Cslib.Crypto.DodisYampolskiyVRF`, and reduces adaptive pseudorandomness
on `{0, ..., B n - 1}` **with no post-challenge oracle queries** to `PairingGroupFamily.QDBDHI`.

This development is inspired by [DodisYampolskiy2005] (Definition 1, Definition 5, Construction
in Section 4.2, and Theorem 2, pp. 416–431), and differs materially in three respects (so
`PairingGroupFamily.QDBDHI.dyVrfPreChallengeSecure` is presented as an original result, not as a
theorem of that paper):

1. **No post-challenge oracle queries:** `VRFAdversary.guess` receives only
   `(yStarWord, stateWord)` and has no access to a post-challenge evaluation oracle (unlike
   [DodisYampolskiy2005], Definition 1(3) and Theorem 2's Guess stage).
2. **Randomized base in `pk`:** `dyWordKeyGen` generates a fresh random nonzero base `δ • g₀` in
   `pk.1` (`sk = (δ, s)`), whereas [DodisYampolskiy2005] fixes a single generator `g` in the
   public parameters (`PK = g^s`, `SK = s`). Verification `dyWordVerify` accordingly checks
   `pk.1 ≠ encode d 0` so uniqueness holds unconditionally for every decodable `(g₀', pk₁)`.
3. **Asymmetric / zero-inclusive novel `QDBDHI`:** `PairingGroupFamily.QDBDHI` exposes `α • g₁` in
   `G₁`, draws `α` uniformly from `ZMod q` (with `0⁻¹ = 0`) rather than `(ZMod q)ˣ`, and permits
   arbitrary `setup`.

## Main definitions

- `Cslib.Crypto.DodisYampolskiyVRF.dyParams`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordKeyGen`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordEvalWithProof`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordVerify`
- `Cslib.Crypto.DodisYampolskiyVRF.VRFAdversary`
- `Cslib.Crypto.DodisYampolskiyVRF.VRFAdversary.IsPPT`
- `Cslib.Crypto.DodisYampolskiyVRF.dyVrfRealGame`
- `Cslib.Crypto.DodisYampolskiyVRF.dyVrfIdealGame`
- `Cslib.Crypto.DodisYampolskiyVRF.dyVrfToQDBDHIDistinguisher`

## Main results

- `Cslib.Crypto.DodisYampolskiyVRF.isPPTOn_dyWordKeyGen`
- `Cslib.Crypto.DodisYampolskiyVRF.computableInPolyTime_dyWordEvalWithProof`
- `Cslib.Crypto.DodisYampolskiyVRF.computableInPolyTime_dyWordVerify`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordEvalWithProof_eq_evalWithProof`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordVerify_iff_verify`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordVerify_dyWordEvalWithProof`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordVerify_unique`
- `Cslib.Crypto.DodisYampolskiyVRF.dyVrfToQDBDHIDistinguisher_isPPT`
- `Cslib.Crypto.DodisYampolskiyVRF.dyVrf_advantage_le`
- `Cslib.Crypto.PairingGroupFamily.QDBDHI.dyVrfPreChallengeSecure`
-/

public section

open Turing.MultiTapeTM Cslib.Probability Cslib.Crypto
open scoped ENNReal NNReal

namespace Cslib.Crypto.DodisYampolskiyVRF

open PairingGroupFamily

/-! ### Algebraic parameter bridge and word-level randomized-base VRF -/

/-- Algebraic `DodisYampolskiyVRF.Params` induced by a pairing group family `P` at parameters `d`
with base element `g₀' : P.G₀.Carrier d` and generator `P.G₁.generator d`. -/
@[expose] def dyParams (P : PairingGroupFamily) (d : P.G₀.Desc) (g₀' : P.G₀.Carrier d) :
    Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) where
  pair := P.pair d
  g₁ := g₀'
  g₂ := P.G₁.generator d

/-- Whenever `g₀' ≠ 0`, the induced target `(dyParams P d g₀').target` is nonzero. -/
theorem dyParams_target_ne_zero (P : PairingGroupFamily) (d : P.G₀.Desc)
    {g₀' : P.G₀.Carrier d} (hg₀' : g₀' ≠ 0) :
    (dyParams P d g₀').target ≠ 0 := by
  obtain ⟨δ, rfl⟩ := P.G₀.smul_generator_surjective d g₀'
  have hδ : δ ≠ 0 := by
    rintro rfl
    exact hg₀' (zero_smul _ _)
  dsimp only [dyParams, Params.target]
  rw [LinearMap.map_smul, LinearMap.smul_apply, P.pair_generator]
  exact smul_ne_zero hδ (P.GT.generator_ne_zero d)

/-- Left non-degeneracy of `dyParams P d g₀'` with respect to `P.G₁.generator d`. -/
theorem dyParams_leftNondegenerate (P : PairingGroupFamily) (d : P.G₀.Desc)
    (g₀' : P.G₀.Carrier d) :
    (dyParams P d g₀').LeftNondegenerate := by
  intro a ha
  dsimp only [dyParams] at ha
  obtain ⟨α, hαeq⟩ := P.G₀.smul_generator_surjective d a
  rw [← hαeq, LinearMap.map_smul, LinearMap.smul_apply, P.pair_generator] at ha
  have hα : α = 0 := by
    by_contra hne
    exact smul_ne_zero hne (P.GT.generator_ne_zero d) ha
  rw [← hαeq, hα]
  simp

/-- Word-level key generation for the randomized-base Dodis–Yampolskiy VRF: samples
`δ ∈ {1, ..., q - 1}` and `s ∈ {0, ..., q - 1}` via `sampleExp`, outputting
`((δ, s), (δ • g₀, s • g₁))`. -/
@[expose] noncomputable def dyWordKeyGen (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp ((ℕ × ℕ) × (List Bool × List Bool)) := do
  let δRaw ← P.G₀.sampleExp n d
  let δ := if δRaw = 0 then 1 else δRaw
  let s ← P.G₀.sampleExp n d
  let g₀'Word := P.G₀.smul (d, δ, P.G₀.encode d (P.G₀.generator d))
  let pk₁Word := P.G₁.smul (d, s, P.G₁.encode d (P.G₁.generator d))
  return ((δ, s), (g₀'Word, pk₁Word))

/-- Word-level VRF evaluation with proof: returns `none` when `sk.2 + x ≡ 0 (mod q)` and otherwise
computes `(sk.2 + x)⁻¹ mod q` via Fermat's little theorem `powMod q ((sk.2 + x) % q) (q - 2)` to
output `some (yWord, piWord)`. -/
@[expose] def dyWordEvalWithProof (P : PairingGroupFamily) (d : P.G₀.Desc) (sk : ℕ × ℕ)
    (pk : List Bool × List Bool) (x : ℕ) : Option (List Bool × List Bool) :=
  let q := P.G₀.order d
  if (sk.2 + x) % q = 0 then
    none
  else
    let inv := powMod q ((sk.2 + x) % q) (q - 2)
    let piWord := P.G₀.smul (d, inv, pk.1)
    let yWord := P.pairEncoded (d, piWord, P.G₁.encode d (P.G₁.generator d))
    some (yWord, piWord)

/-- Word-level VRF verification checking that the public base `pk.1` is not the encoded group
identity (`pk.1 != P.G₀.encode d 0`), `pair π (pk₁ + x • g₁) = pair g₀' g₁`, and
`pair π g₁ = y`. -/
@[expose] def dyWordVerify (P : PairingGroupFamily) (d : P.G₀.Desc) (pk : List Bool × List Bool)
    (x : ℕ) (yWord piWord : List Bool) : Bool :=
  let g₁Word := P.G₁.encode d (P.G₁.generator d)
  let pkPlusX := P.G₁.add (d, pk.2, P.G₁.smul (d, x, g₁Word))
  let targetWord := P.pairEncoded (d, pk.1, g₁Word)
  (pk.1 != P.G₀.encode d 0) &&
    (P.pairEncoded (d, piWord, pkPlusX) == targetWord) &&
    (P.pairEncoded (d, piWord, g₁Word) == yWord)

/-- Word-level VRF key generation runs in strict probabilistic polynomial time. -/
theorem isPPTOn_dyWordKeyGen (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary P.G₀.encDesc)
      (encProd (encProd encNat encNat) (encProd encBits encBits))
      (fun p => dyWordKeyGen P p.1 p.2) := by
  have hδ : ComputableInPolyTime
      (fun q : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => if q.1.2 = 0 then 1 else q.1.2)
      (encProd (encProd (encProd encUnary P.G₀.encDesc) encNat) encNat) encNat :=
    ComputableInPolyTime.ite_decide (.decide_eq' (by fun_prop) (.const 0)) (.const 1)
      (by fun_prop)
  have hd : ComputableInPolyTime (fun q : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => q.1.1.2)
      (encProd (encProd (encProd encUnary P.G₀.encDesc) encNat) encNat) P.G₀.encDesc := by fun_prop
  have hs : ComputableInPolyTime (fun q : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => q.2)
      (encProd (encProd (encProd encUnary P.G₀.encDesc) encNat) encNat) encNat := by fun_prop
  have hg₀ := P.G₀.computableInPolyTime_encode_generator hd
  have hg₀' := P.G₀.computableInPolyTime_smul.comp (hd.prod (hδ.prod hg₀))
  have hg₁ := P.G₁.toFamily.computableInPolyTime_encode_generator hd
  have hpk₁ := P.G₁.computableInPolyTime_smul.comp (hd.prod (hs.prod hg₁))
  have hdet : ComputableInPolyTime
      (fun q : ((ℕ × P.G₀.Desc) × ℕ) × ℕ =>
        ((if q.1.2 = 0 then 1 else q.1.2, q.2),
         (P.G₀.smul (q.1.1.2, if q.1.2 = 0 then 1 else q.1.2,
            P.G₀.encode q.1.1.2 (P.G₀.generator q.1.1.2)),
          P.G₁.smul (q.1.1.2, q.2, P.G₁.encode q.1.1.2 (P.G₁.generator q.1.1.2)))))
      (encProd (encProd (encProd encUnary P.G₀.encDesc) encNat) encNat)
      (encProd (encProd encNat encNat) (encProd encBits encBits)) :=
    (hδ.prod hs).prod (hg₀'.prod hpk₁)
  have h1 : IsPPTOn (encProd encUnary P.G₀.encDesc) encNat
      (fun p => P.G₀.sampleExp p.1 p.2) := by fun_prop
  have h2 : IsPPTOn (encProd (encProd encUnary P.G₀.encDesc) encNat) encNat
      (fun q => P.G₀.sampleExp q.1.1 q.1.2) := by fun_prop
  exact (IsPPTOn.bind_pair h1 (IsPPTOn.map_pair h2 hdet)).congr fun p => by
    simp [dyWordKeyGen]

/-- Word-level VRF evaluation with proof runs in deterministic polynomial time. -/
theorem computableInPolyTime_dyWordEvalWithProof (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × (ℕ × ℕ) × (List Bool × List Bool) × ℕ =>
        dyWordEvalWithProof P p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd P.G₀.encDesc
        (encProd (encProd encNat encNat) (encProd (encProd encBits encBits) encNat)))
      (encSilentOption (encProd encBits encBits)) := by
  unfold dyWordEvalWithProof
  let E := encProd P.G₀.encDesc
    (encProd (encProd encNat encNat) (encProd (encProd encBits encBits) encNat))
  have hd : ComputableInPolyTime
      (fun p : P.G₀.Desc × (ℕ × ℕ) × (List Bool × List Bool) × ℕ => p.1) E P.G₀.encDesc := by
    fun_prop
  have hpk1 : ComputableInPolyTime
      (fun p : P.G₀.Desc × (ℕ × ℕ) × (List Bool × List Bool) × ℕ => p.2.2.1.1) E encBits := by
    fun_prop
  have hmod : ComputableInPolyTime
      (fun p : P.G₀.Desc × (ℕ × ℕ) × (List Bool × List Bool) × ℕ =>
        (p.2.1.2 + p.2.2.2) % P.G₀.order p.1) E encNat :=
    .binary_mod' (.binary_add' (by fun_prop) (by fun_prop)) (by fun_prop)
  have hpow : ComputableInPolyTime
      (fun p : P.G₀.Desc × (ℕ × ℕ) × (List Bool × List Bool) × ℕ =>
        powMod (P.G₀.order p.1) ((p.2.1.2 + p.2.2.2) % P.G₀.order p.1) (P.G₀.order p.1 - 2))
      E encNat :=
    computableInPolyTime_powMod (by fun_prop) hmod (.binary_sub' (by fun_prop) (.const 2))
  have hpi := P.G₀.computableInPolyTime_smul.comp (hd.prod (hpow.prod hpk1))
  have hg₁ := P.G₁.toFamily.computableInPolyTime_encode_generator hd
  have hy := P.computableInPolyTime_pairEncoded.comp (hd.prod (hpi.prod hg₁))
  have hsome := (ComputableInPolyTime.optionSome (encProd encBits encBits)).comp (hy.prod hpi)
  exact ComputableInPolyTime.ite_decide (.decide_eq' hmod (.const 0)) (.const none) hsome

private abbrev VerifyIn (P : PairingGroupFamily) :=
  P.G₀.Desc × (List Bool × List Bool) × ℕ × List Bool × List Bool

/-- Word-level VRF verification runs in deterministic polynomial time. -/
theorem computableInPolyTime_dyWordVerify (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × (List Bool × List Bool) × ℕ × List Bool × List Bool =>
        dyWordVerify P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd P.G₀.encDesc
        (encProd (encProd encBits encBits) (encProd encNat (encProd encBits encBits))))
      encBool := by
  unfold dyWordVerify
  let E := encProd P.G₀.encDesc
    (encProd (encProd encBits encBits) (encProd encNat (encProd encBits encBits)))
  have hd : ComputableInPolyTime (fun p : VerifyIn P => p.1) E P.G₀.encDesc := by fun_prop
  have hpk1 : ComputableInPolyTime (fun p : VerifyIn P => p.2.1.1) E encBits := by fun_prop
  have hpk2 : ComputableInPolyTime (fun p : VerifyIn P => p.2.1.2) E encBits := by fun_prop
  have hxNat : ComputableInPolyTime (fun p : VerifyIn P => p.2.2.1) E encNat := by fun_prop
  have hy : ComputableInPolyTime (fun p : VerifyIn P => p.2.2.2.1) E encBits := by fun_prop
  have hpi : ComputableInPolyTime (fun p : VerifyIn P => p.2.2.2.2) E encBits := by fun_prop
  have hg₁ := P.G₁.toFamily.computableInPolyTime_encode_generator hd
  have hne0 := ComputableInPolyTime.bool_not.comp
    (hpk1.beq (P.G₀.computableInPolyTime_encode_zero hd))
  have hx := P.G₁.computableInPolyTime_smul.comp (hd.prod (hxNat.prod hg₁))
  have hpkx := P.G₁.computableInPolyTime_add.comp (hd.prod (hpk2.prod hx))
  have htgt := P.computableInPolyTime_pairEncoded.comp (hd.prod (hpk1.prod hg₁))
  have hp₁ := P.computableInPolyTime_pairEncoded.comp (hd.prod (hpi.prod hpkx))
  have hp₂ := P.computableInPolyTime_pairEncoded.comp (hd.prod (hpi.prod hg₁))
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hne0 (hp₁.beq htgt))
    (hp₂.beq hy)

private lemma mod_eq_zero_iff_zmod_add_eq_zero {q : ℕ} (a b : ℕ) :
    (a + b) % q = 0 ↔ ((a : ZMod q) + (b : ZMod q)) = 0 := by
  rw [← Nat.cast_add, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]

/-- Exact equivalence between word-level `dyWordEvalWithProof` and algebraic
`Params.evalWithProof`. -/
theorem dyWordEvalWithProof_eq_evalWithProof (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sk : ℕ × ℕ) (g₀' : P.G₀.Carrier d) (pk₁Word : List Bool) (x : ℕ) :
    dyWordEvalWithProof P d sk (P.G₀.encode d g₀', pk₁Word) x =
      ((dyParams P d g₀').evalWithProof (sk.2 : ZMod (P.G₀.order d))
        (x : ZMod (P.G₀.order d))).map fun out =>
        (P.GT.encode d out.value, P.G₀.encode d out.proof) := by
  dsimp only [dyWordEvalWithProof, Params.evalWithProof]
  by_cases hadd : ((sk.2 : ZMod (P.G₀.order d)) + (x : ZMod (P.G₀.order d))) = 0
  · have hmod : (sk.2 + x) % P.G₀.order d = 0 :=
      (mod_eq_zero_iff_zmod_add_eq_zero (q := P.G₀.order d) sk.2 x).mpr hadd
    simp [hadd, hmod]
  · have hmod : (sk.2 + x) % P.G₀.order d ≠ 0 := fun h0 =>
      hadd ((mod_eq_zero_iff_zmod_add_eq_zero (q := P.G₀.order d) sk.2 x).mp h0)
    simp only [hmod, hadd, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq]
    have hinv :
        (powMod (P.G₀.order d) ((sk.2 + x) % P.G₀.order d) (P.G₀.order d - 2) :
          ZMod (P.G₀.order d)) =
          ((sk.2 : ZMod (P.G₀.order d)) + (x : ZMod (P.G₀.order d)))⁻¹ := by
      have hval : (((sk.2 : ZMod (P.G₀.order d)) + (x : ZMod (P.G₀.order d)))).val =
          (sk.2 + x) % P.G₀.order d := by
        rw [← Nat.cast_add, ZMod.val_natCast]
      rw [← hval]
      exact powMod_sub_two_zmod _ hadd
    have hpi : P.G₀.smul (d,
        powMod (P.G₀.order d) ((sk.2 + x) % P.G₀.order d) (P.G₀.order d - 2),
        P.G₀.encode d g₀') =
        P.G₀.encode d ((dyParams P d g₀').proof (sk.2 : ZMod (P.G₀.order d))
          (x : ZMod (P.G₀.order d))) := by
      rw [P.G₀.smul_encode, hinv]; rfl
    refine ⟨?_, hpi⟩
    rw [hpi, P.pairEncoded_encode]
    dsimp only [dyParams, Params.proof, Params.eval, Params.target]
    rw [LinearMap.map_smul, LinearMap.smul_apply]

/-- Exact equivalence between word-level `dyWordVerify` and algebraic `Params.verify` together
with non-identity of the base element `g₀'`. -/
theorem dyWordVerify_iff_verify (P : PairingGroupFamily) (d : P.G₀.Desc)
    (g₀' : P.G₀.Carrier d) (pk₁ : P.G₁.Carrier d) (x : ℕ)
    (y : P.GT.Carrier d) (π : P.G₀.Carrier d) :
    dyWordVerify P d (P.G₀.encode d g₀', P.G₁.encode d pk₁) x
      (P.GT.encode d y) (P.G₀.encode d π) = true ↔
      g₀' ≠ 0 ∧ (dyParams P d g₀').verify pk₁ (x : ZMod (P.G₀.order d)) y π := by
  dsimp only [dyWordVerify, dyParams, Params.verify, Params.target]
  rw [P.G₁.smul_encode, P.G₁.add_encode, P.pairEncoded_encode, P.pairEncoded_encode,
    P.pairEncoded_encode, Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne,
    (P.G₀.encode_injective d).ne_iff, beq_iff_eq, beq_iff_eq,
    (P.GT.encode_injective d).eq_iff, (P.GT.encode_injective d).eq_iff, and_assoc]

/-- Word-level completeness: any output of `dyWordEvalWithProof` under a nonzero base `g₀'` passes
`dyWordVerify`. -/
theorem dyWordVerify_dyWordEvalWithProof (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sk : ℕ × ℕ) (g₀' : P.G₀.Carrier d) (hg₀' : g₀' ≠ 0) (x : ℕ) {yWord piWord : List Bool}
    (heval : dyWordEvalWithProof P d sk
      (P.G₀.encode d g₀', P.G₁.encode d ((sk.2 : ZMod (P.G₀.order d)) • P.G₁.generator d)) x =
      some (yWord, piWord)) :
    dyWordVerify P d
      (P.G₀.encode d g₀', P.G₁.encode d ((sk.2 : ZMod (P.G₀.order d)) • P.G₁.generator d))
      x yWord piWord = true := by
  rw [dyWordEvalWithProof_eq_evalWithProof, Option.map_eq_some_iff] at heval
  obtain ⟨out, hout, hmk⟩ := heval
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
  obtain ⟨hadd, rfl⟩ := ((dyParams P d g₀').evalWithProof_eq_some_iff _ _ out).mp hout
  exact (dyWordVerify_iff_verify P d g₀' _ x _ _).mpr
    ⟨hg₀', (dyParams P d g₀').verify_eval_proof hadd⟩

/-- Unconditional word-level VRF uniqueness for every decodable public key `(g₀', pk₁)` and
decodable output/proof `(y, π)` across all inputs `x : ℕ` (including when `pk₁ + x • g₁ = 0` or
`g₀' = 0`). -/
theorem dyWordVerify_unique (P : PairingGroupFamily) (d : P.G₀.Desc)
    (g₀' : P.G₀.Carrier d) (pk₁ : P.G₁.Carrier d) (x : ℕ)
    {y₁ y₂ : P.GT.Carrier d} {π₁ π₂ : P.G₀.Carrier d}
    (hv₁ : dyWordVerify P d (P.G₀.encode d g₀', P.G₁.encode d pk₁) x
      (P.GT.encode d y₁) (P.G₀.encode d π₁) = true)
    (hv₂ : dyWordVerify P d (P.G₀.encode d g₀', P.G₁.encode d pk₁) x
      (P.GT.encode d y₂) (P.G₀.encode d π₂) = true) :
    P.GT.encode d y₁ = P.GT.encode d y₂ ∧ P.G₀.encode d π₁ = P.G₀.encode d π₂ := by
  obtain ⟨hg₀', hv₁'⟩ := (dyWordVerify_iff_verify P d g₀' pk₁ x y₁ π₁).mp hv₁
  obtain ⟨_, hv₂'⟩ := (dyWordVerify_iff_verify P d g₀' pk₁ x y₂ π₂).mp hv₂
  obtain ⟨s, rfl⟩ := P.G₁.toFamily.smul_generator_surjective d pk₁
  change (dyParams P d g₀').verify ((dyParams P d g₀').pk s) (x : ZMod _) y₁ π₁ at hv₁'
  change (dyParams P d g₀').verify ((dyParams P d g₀').pk s) (x : ZMod _) y₂ π₂ at hv₂'
  obtain ⟨hy, hpi⟩ := (dyParams P d g₀').verify_unique
    (dyParams_leftNondegenerate P d g₀') (dyParams_target_ne_zero P d hg₀') s (x : ZMod _)
    hv₁' hv₂'
  exact ⟨congrArg _ hy, congrArg _ hpi⟩

/-! ### Adaptive VRF pseudorandomness experiment (no post-challenge queries) and `q`-DBDHI
reduction -/

/-- An adaptive VRF distinguisher **without post-challenge oracle queries**: `choose` adaptively
queries a VRF evaluation oracle on binary words and outputs a challenge index `xStar` together with
state bits; `guess` receives `(yStarWord, stateWord)` and outputs a decision bit. -/
structure VRFAdversary where
  /-- Adaptive query phase outputting `(xStar, stateWord)`. -/
  choose : ℕ → List Bool → WordOracleComp Unit (ℕ × List Bool)
  /-- Distinguishing phase given `(yStarWord, stateWord)` with no evaluation oracle. -/
  guess : ℕ → List Bool × List Bool → ProbComp Bool

/-- Uniform strict PPT admissibility for a `VRFAdversary`. -/
@[expose] def VRFAdversary.IsPPT (A : VRFAdversary) : Prop :=
  IsOraclePPT (encProd encNat encBits) A.choose ∧
  IsPPTOn (encProd encUnary (encProd encBits encBits)) encBool (fun p => A.guess p.1 p.2)

/-- Stateful VRF evaluation oracle recording queried inputs `x < B n` and rejecting out-of-domain
or undefined queries with `[]`. -/
@[expose] def dyVrfOracle (P : PairingGroupFamily) (B : ℕ → ℕ) (n : ℕ) (d : P.G₀.Desc)
    (sk : ℕ × ℕ) (pkWord : List Bool × List Bool) :
    Unit × List Bool → StateT (List ℕ) ProbComp (List Bool)
  | (_, reqBits), queried =>
    let xq := ofBits reqBits
    if xq < B n then
      match dyWordEvalWithProof P d sk pkWord xq with
      | some out => pure (encProd encBits encBits out, xq :: queried)
      | none => pure ([], xq :: queried)
    else
      pure ([], queried)

/-- Real adaptive VRF pseudorandomness game on `{0, ..., B n - 1}` (no post-challenge oracle
queries): `yStarWord` is the genuine VRF evaluation at `xStar` whenever `xStar < B n`,
`xStar ∉ queried`, and `dyWordEvalWithProof` is defined at `xStar`. -/
@[expose] noncomputable def dyVrfRealGame (P : PairingGroupFamily) (B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let (sk, pkWord) ← ProbComp.eval (dyWordKeyGen P n d)
  let inWord := encProd P.G₀.encDesc (encProd encBits encBits) (d, pkWord)
  let ((xStar, stateWord), queried) ←
    ProbComp.eval
      ((ProbOracleComp.runState (A.choose n inWord) (dyVrfOracle P B n d sk pkWord)).run [])
  if !(xStar < B n) || decide (xStar ∈ queried) then
    return false
  else
    match dyWordEvalWithProof P d sk pkWord xStar with
    | none => return false
    | some (yStarWord, _) => ProbComp.eval (A.guess n (yStarWord, stateWord))

/-- Ideal adaptive VRF pseudorandomness game on `{0, ..., B n - 1}` (no post-challenge oracle
queries): `yStarWord` is a fresh uniform target-group element `β • gT` whenever `xStar < B n`,
`xStar ∉ queried`, and `dyWordEvalWithProof` is defined at `xStar`. -/
@[expose] noncomputable def dyVrfIdealGame (P : PairingGroupFamily) (B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let (sk, pkWord) ← ProbComp.eval (dyWordKeyGen P n d)
  let inWord := encProd P.G₀.encDesc (encProd encBits encBits) (d, pkWord)
  let ((xStar, stateWord), queried) ←
    ProbComp.eval
      ((ProbOracleComp.runState (A.choose n inWord) (dyVrfOracle P B n d sk pkWord)).run [])
  if !(xStar < B n) || decide (xStar ∈ queried) then
    return false
  else
    match dyWordEvalWithProof P d sk pkWord xStar with
    | none => return false
    | some _ =>
      let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d), stateWord))

private noncomputable def dyVrfSimReply (P : PairingGroupFamily) (B : ℕ → ℕ) (n : ℕ) (d : P.G₀.Desc)
    (xGuess r : ℕ) (powersWords : List (List Bool)) (xq : ℕ) : List Bool :=
  let q := P.G₀.order d
  let xqUnary := min (B n) xq
  let qCoeffs := shiftedLinearPoly q (B n) xGuess (some xqUnary)
  let piWord := P.G₀.smul (d, r, P.G₀.evalPowers (P.G₀.elemLenBound d) d qCoeffs powersWords)
  let yWord := P.pairEncoded (d, piWord, P.G₁.encode d (P.G₁.generator d))
  encProd encBits encBits (yWord, piWord)

private noncomputable def dyVrfSimOracle (P : PairingGroupFamily) (B : ℕ → ℕ) (n : ℕ)
    (d : P.G₀.Desc) (xGuess r : ℕ) (powersWords : List (List Bool)) :
    Unit × List Bool → StateT Bool ProbComp (List Bool)
  | (_, reqBits), aborted =>
    let xq := ofBits reqBits
    if xq < B n then
      if xq == xGuess then
        pure ([], true)
      else
        pure (dyVrfSimReply P B n d xGuess r powersWords xq, aborted)
    else
      pure ([], aborted)

private noncomputable def dyVrfSimBad (P : PairingGroupFamily) (B : ℕ → ℕ) (x : QDBDHIInput P)
    (xGuess : ℕ) : Bool :=
  let d := x.groupParameters
  let powersWords := x.powers₀.map (P.G₀.encode d)
  let fCoeffs := shiftedLinearPoly (P.G₀.order d) (B x.secParam) xGuess none
  P.G₀.evalPowers (P.G₀.elemLenBound d) d fCoeffs powersWords == P.G₀.encode d 0 ||
    P.G₁.encode d x.leftOne == P.G₁.encode d 0

private noncomputable def dyVrfSimInput (P : PairingGroupFamily) (B : ℕ → ℕ) (x : QDBDHIInput P)
    (xGuess r : ℕ) : List Bool :=
  let d := x.groupParameters
  let q := P.G₀.order d
  let powersWords := x.powers₀.map (P.G₀.encode d)
  let fCoeffs := shiftedLinearPoly q (B x.secParam) xGuess none
  let g₀Raw := P.G₀.evalPowers (P.G₀.elemLenBound d) d fCoeffs powersWords
  let g₁Word := P.G₁.encode d (P.G₁.generator d)
  let g₀'Word := P.G₀.smul (d, r, g₀Raw)
  let pk₁Word := P.G₁.add (d, P.G₁.encode d x.leftOne,
    P.G₁.smul (d, (q - xGuess % q) % q, g₁Word))
  encProd P.G₀.encDesc (encProd encBits encBits) (d, (g₀'Word, pk₁Word))

private noncomputable def dyVrfSimChallengeWord (P : PairingGroupFamily) (B : ℕ → ℕ)
    (x : QDBDHIInput P) (xGuess r : ℕ) : List Bool :=
  let d := x.groupParameters
  let q := P.G₀.order d
  let powersWords := x.powers₀.map (P.G₀.encode d)
  let fCoeffs := shiftedLinearPoly q (B x.secParam) xGuess none
  let g₁Word := P.G₁.encode d (P.G₁.generator d)
  let pairGWord := P.pairEncoded
    (d, P.G₀.evalPowers (P.G₀.elemLenBound d) d fCoeffs.tail powersWords, g₁Word)
  let zWord := P.GT.encode d x.targetChallenge
  P.GT.add (d, P.GT.smul (d, (r * fCoeffs.headD 0) % q, zWord),
    P.GT.smul (d, r, pairGWord))

private noncomputable def dyVrfSimAfterChoose (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (x : QDBDHIInput P) (xGuess r : ℕ)
    (res : (ℕ × List Bool) × Bool) : ProbComp Bool :=
  let ((xStar, stateWord), aborted) := res
  if aborted || !(xStar < B x.secParam) || !(xStar == xGuess) then
    return false
  else
    A.guess x.secParam (dyVrfSimChallengeWord P B x xGuess r, stateWord)

private noncomputable def dyVrfSimRunWithR (P : PairingGroupFamily) (B : ℕ → ℕ) (A : VRFAdversary)
    (x : QDBDHIInput P) (xGuess r : ℕ) : ProbComp Bool :=
  if dyVrfSimBad P B x xGuess then
    return false
  else do
    let d := x.groupParameters
    let powersWords := x.powers₀.map (P.G₀.encode d)
    let res ← (ProbOracleComp.runState (A.choose x.secParam (dyVrfSimInput P B x xGuess r))
      (dyVrfSimOracle P B x.secParam d xGuess r powersWords)).run false
    dyVrfSimAfterChoose P B A x xGuess r res

private noncomputable def dyVrfSimWithGuess (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (x : QDBDHIInput P) (xGuess : ℕ) : ProbComp Bool := do
  let rRaw ← P.G₀.sampleExp x.secParam x.groupParameters
  let r := if rRaw = 0 then 1 else rRaw
  dyVrfSimRunWithR P B A x xGuess r

/-- Uniform strict PPT `q`-DBDHI distinguisher constructed from an adaptive VRF adversary `A`. -/
noncomputable def dyVrfToQDBDHIDistinguisher (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) : P.QDBDHIDistinguisher :=
  fun n d powers₀ u₁ z => do
    if !(0 < B n && B n ≤ P.G₀.order d) then
      return false
    else
      let xGuess ← ProbComp.sampleDyadicIndex (B n - 1)
      if !(xGuess < B n) then
        return false
      else
        dyVrfSimWithGuess P B A ⟨n, d, powers₀, u₁, z⟩ xGuess

/-! ### Strict PPT certification for `dyVrfToQDBDHIDistinguisher` -/

private abbrev SimCaller (P : PairingGroupFamily) := (QDBDHIInput P × ℕ) × ℕ

private abbrev simCallerEnc (P : PairingGroupFamily) : SimCaller P ↪ List Bool :=
  encProd (encProd P.encQDBDHIInput encUnary) encNat

private lemma computableInPolyTime_dyVrfSimReply (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun p : SimCaller P × List Bool =>
        dyVrfSimReply P B p.1.1.1.secParam p.1.1.1.groupParameters p.1.1.2 p.1.2
          (p.1.1.1.powers₀.map (P.G₀.encode p.1.1.1.groupParameters)) (ofBits p.2))
      (encProd (simCallerEnc P) encBits) encBits := by
  unfold dyVrfSimReply
  have hxIn : ComputableInPolyTime (fun p : SimCaller P × List Bool => p.1.1.1)
      (encProd (simCallerEnc P) encBits) P.encQDBDHIInput := by fun_prop
  have hd : ComputableInPolyTime (fun p : SimCaller P × List Bool => p.1.1.1.groupParameters)
      (encProd (simCallerEnc P) encBits) P.G₀.encDesc := by fun_prop
  have hn : ComputableInPolyTime (fun p : SimCaller P × List Bool => p.1.1.1.secParam)
      (encProd (simCallerEnc P) encBits) encUnary := by fun_prop
  have hxGuess : ComputableInPolyTime (fun p : SimCaller P × List Bool => p.1.1.2)
      (encProd (simCallerEnc P) encBits) encUnary := by fun_prop
  have hr : ComputableInPolyTime (fun p : SimCaller P × List Bool => p.1.2)
      (encProd (simCallerEnc P) encBits) encNat := by fun_prop
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hbound := hB.comp hn
  have hbits : ComputableInPolyTime (fun p : SimCaller P × List Bool => ofBits p.2)
      (encProd (simCallerEnc P) encBits) encNat := by fun_prop
  have hxq := ComputableInPolyTime.binary_min_unary' hbound hbits
  have hskip := (ComputableInPolyTime.optionSome encUnary).comp hxq
  have hqCoeffs := computableInPolyTime_shiftedLinearPoly
    (fun p : SimCaller P × List Bool => (P.G₀.prime_order p.1.1.1.groupParameters).pos)
    hq hbound hxGuess hskip
  have hpowers := (encQDBDHIInput_powers₀_bits P).comp hxIn
  have heval := P.G₀.computableInPolyTime_evalPowers
    (P.G₀.computableInPolyTime_elemLenBound hd) hd hqCoeffs hpowers
  have hpi := P.G₀.computableInPolyTime_smul.comp (hd.prod (hr.prod heval))
  have hg₁ := P.G₁.toFamily.computableInPolyTime_encode_generator hd
  have hy := P.computableInPolyTime_pairEncoded.comp (hd.prod (hpi.prod hg₁))
  exact ComputableInPolyTime.encoding_comp (hy.prod hpi)

private lemma computableInPolyTime_dyVrfPrep (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun caller : SimCaller P =>
        (caller.1.1.secParam, dyVrfSimInput P B caller.1.1 caller.1.2 caller.2))
      (simCallerEnc P) (encProd encUnary encBits) := by
  unfold dyVrfSimInput
  have hxIn : ComputableInPolyTime (fun c : SimCaller P => c.1.1)
      (simCallerEnc P) P.encQDBDHIInput := by fun_prop
  have hd : ComputableInPolyTime (fun c : SimCaller P => c.1.1.groupParameters)
      (simCallerEnc P) P.G₀.encDesc := by fun_prop
  have hn : ComputableInPolyTime (fun c : SimCaller P => c.1.1.secParam)
      (simCallerEnc P) encUnary := by fun_prop
  have hxGuess : ComputableInPolyTime (fun c : SimCaller P => c.1.2)
      (simCallerEnc P) encUnary := by fun_prop
  have hr : ComputableInPolyTime (fun c : SimCaller P => c.2)
      (simCallerEnc P) encNat := by fun_prop
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hbound := hB.comp hn
  have hnone := ComputableInPolyTime.const (encIn := simCallerEnc P)
    (encOut := encSilentOption encUnary) (none : Option ℕ)
  have hfCoeffs := computableInPolyTime_shiftedLinearPoly
    (fun c : SimCaller P => (P.G₀.prime_order c.1.1.groupParameters).pos)
    hq hbound hxGuess hnone
  have hg₀Raw := P.G₀.computableInPolyTime_evalPowers
    (P.G₀.computableInPolyTime_elemLenBound hd) hd hfCoeffs
    ((encQDBDHIInput_powers₀_bits P).comp hxIn)
  have hg₀' := P.G₀.computableInPolyTime_smul.comp (hd.prod (hr.prod hg₀Raw))
  have hg₁ := P.G₁.toFamily.computableInPolyTime_encode_generator hd
  have hxBin := ComputableInPolyTime.unary_to_binary.comp hxGuess
  have hneg := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sub' hq (ComputableInPolyTime.binary_mod' hxBin hq)) hq
  have hshift := P.G₁.computableInPolyTime_smul.comp (hd.prod (hneg.prod hg₁))
  have hpk₁ := P.G₁.computableInPolyTime_add.comp
    (hd.prod ((encQDBDHIInput_leftOne_polyTime P hxIn).prod hshift))
  exact hn.prod (ComputableInPolyTime.encoding_comp (hd.prod (hg₀'.prod hpk₁)))

private lemma isPPTOn_dyVrfSimOracle (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    IsPPTOn (encHandlerCall (simCallerEnc P) (encFinEnum Unit) encBool)
      (encProd encBits encBool)
      (fun h : SimCaller P × (Unit × List Bool) × Bool =>
        dyVrfSimOracle P B h.1.1.1.secParam h.1.1.1.groupParameters h.1.1.2 h.1.2
          (h.1.1.1.powers₀.map (P.G₀.encode h.1.1.1.groupParameters)) h.2.1 h.2.2) := by
  have hreply := computableInPolyTime_dyVrfSimReply P hB
  have horacleDet : ComputableInPolyTime
      (fun h : SimCaller P × (Unit × List Bool) × Bool =>
        let xq := ofBits h.2.1.2
        if xq + 1 ≤ B h.1.1.1.secParam then
          if xq = h.1.1.2 then ([], true)
          else
            (dyVrfSimReply P B h.1.1.1.secParam h.1.1.1.groupParameters h.1.1.2 h.1.2
              (h.1.1.1.powers₀.map (P.G₀.encode h.1.1.1.groupParameters)) xq, h.2.2)
        else ([], h.2.2))
      (encHandlerCall (simCallerEnc P) (encFinEnum Unit) encBool)
      (encProd encBits encBool) := by
    unfold encHandlerCall simCallerEnc
    have hxq : ComputableInPolyTime (fun h : SimCaller P × (Unit × List Bool) × Bool =>
        ofBits h.2.1.2)
        (encProd (encProd (encProd P.encQDBDHIInput encUnary) encNat)
          (encProd (encProd (encFinEnum Unit) encBits) encBool)) encNat := by fun_prop
    have hbBin : ComputableInPolyTime (fun h : SimCaller P × (Unit × List Bool) × Bool =>
        B h.1.1.1.secParam)
        (encProd (encProd (encProd P.encQDBDHIInput encUnary) encNat)
          (encProd (encProd (encFinEnum Unit) encBits) encBool)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hxGuess : ComputableInPolyTime (fun h : SimCaller P × (Unit × List Bool) × Bool =>
        h.1.1.2)
        (encProd (encProd (encProd P.encQDBDHIInput encUnary) encNat)
          (encProd (encProd (encFinEnum Unit) encBits) encBool)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have harg : ComputableInPolyTime
        (fun h : SimCaller P × (Unit × List Bool) × Bool => (h.1, h.2.1.2))
        (encProd (encProd (encProd P.encQDBDHIInput encUnary) encNat)
          (encProd (encProd (encFinEnum Unit) encBits) encBool))
        (encProd (simCallerEnc P) encBits) := by
      unfold simCallerEnc; fun_prop
    have hstate : ComputableInPolyTime
        (fun h : SimCaller P × (Unit × List Bool) × Bool => h.2.2)
        (encProd (encProd (encProd P.encQDBDHIInput encUnary) encNat)
          (encProd (encProd (encFinEnum Unit) encBits) encBool)) encBool := by fun_prop
    exact ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.binary_le' (ComputableInPolyTime.binary_add' hxq (.const 1)) hbBin)
      (ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hxq hxGuess)
        (ComputableInPolyTime.const ([], true)) ((hreply.comp harg).prod hstate))
      ((ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod hstate)
  exact horacleDet.isPPTOn.congr fun ⟨c, ⟨u, req⟩, s⟩ => by
    dsimp only [dyVrfSimOracle]
    by_cases h1 : ofBits req < B c.1.1.secParam
    · have h1' : ofBits req + 1 ≤ B c.1.1.secParam := Nat.lt_iff_add_one_le.mp h1
      by_cases h2 : ofBits req = c.1.2
      · simp [h2, h2 ▸ h1]
      · simp [h1, h1', h2]
    · have h1' : ¬(ofBits req + 1 ≤ B c.1.1.secParam) := mt Nat.lt_iff_add_one_le.mpr h1
      simp [h1, h1']

private lemma isPPTOn_dyVrfSimRun (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary)
    {A : VRFAdversary} (hA : IsOraclePPT (encProd encNat encBits) A.choose) :
    IsPPTOn (simCallerEnc P) (encProd (encProd encNat encBits) encBool)
      (fun caller : SimCaller P =>
        let x := caller.1.1
        let powersWords := x.powers₀.map (P.G₀.encode x.groupParameters)
        (ProbOracleComp.runState (A.choose x.secParam (dyVrfSimInput P B x caller.1.2 caller.2))
          (dyVrfSimOracle P B x.secParam x.groupParameters caller.1.2 caller.2 powersWords)).run
          false) := by
  let replyFn : SimCaller P × List Bool → List Bool := fun p =>
    dyVrfSimReply P B p.1.1.1.secParam p.1.1.1.groupParameters p.1.1.2 p.1.2
      (p.1.1.1.powers₀.map (P.G₀.encode p.1.1.1.groupParameters)) (ofBits p.2)
  have hreply := computableInPolyTime_dyVrfSimReply P hB
  have hresComp : ComputableInPolyTime
      (fun pair : SimCaller P × List Bool => (replyFn pair).length + 1)
      (encProd (simCallerEnc P) encBits) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.length_bits.comp hreply) (.const 1)
  refine IsOraclePPT.isPPTOn_runState hA (operationEncoding := encFinEnum Unit)
    (prepare := fun caller : SimCaller P =>
      (caller.1.1.secParam, dyVrfSimInput P B caller.1.1 caller.1.2 caller.2))
    (initial := fun _ => false)
    (resources := fun caller reqBits => (replyFn (caller, reqBits)).length + 1)
    (computableInPolyTime_dyVrfPrep P hB) (isPPTOn_dyVrfSimOracle P hB)
    (.const false) (fun _ _ => True) (fun _ => trivial) hresComp ?_
  intro c req s _ res hres
  dsimp only [dyVrfSimOracle] at hres
  split_ifs at hres with hlt heq <;>
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres <;>
    subst hres <;>
    refine ⟨trivial, ?_, by simp [encBool]⟩ <;> simp [replyFn]

private lemma computableInPolyTime_dyVrfGuessIn (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun q : SimCaller P × (ℕ × List Bool) × Bool =>
        (q.1.1.1.secParam, (dyVrfSimChallengeWord P B q.1.1.1 q.1.1.2 q.1.2, q.2.1.2)))
      (encProd (simCallerEnc P) (encProd (encProd encNat encBits) encBool))
      (encProd encUnary (encProd encBits encBits)) := by
  unfold dyVrfSimChallengeWord
  have hxIn : ComputableInPolyTime (fun q : SimCaller P × (ℕ × List Bool) × Bool => q.1.1.1)
      (encProd (simCallerEnc P) (encProd (encProd encNat encBits) encBool)) P.encQDBDHIInput := by
    fun_prop
  have hd : ComputableInPolyTime
      (fun q : SimCaller P × (ℕ × List Bool) × Bool => q.1.1.1.groupParameters)
      (encProd (simCallerEnc P) (encProd (encProd encNat encBits) encBool)) P.G₀.encDesc := by
    fun_prop
  have hn : ComputableInPolyTime
      (fun q : SimCaller P × (ℕ × List Bool) × Bool => q.1.1.1.secParam)
      (encProd (simCallerEnc P) (encProd (encProd encNat encBits) encBool)) encUnary := by
    fun_prop
  have hxGuess : ComputableInPolyTime
      (fun q : SimCaller P × (ℕ × List Bool) × Bool => q.1.1.2)
      (encProd (simCallerEnc P) (encProd (encProd encNat encBits) encBool)) encUnary := by
    fun_prop
  have hr : ComputableInPolyTime (fun q : SimCaller P × (ℕ × List Bool) × Bool => q.1.2)
      (encProd (simCallerEnc P) (encProd (encProd encNat encBits) encBool)) encNat := by
    fun_prop
  have hst : ComputableInPolyTime (fun q : SimCaller P × (ℕ × List Bool) × Bool => q.2.1.2)
      (encProd (simCallerEnc P) (encProd (encProd encNat encBits) encBool)) encBits := by
    fun_prop
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hbound := hB.comp hn
  have hnone := ComputableInPolyTime.const
    (encIn := encProd (simCallerEnc P) (encProd (encProd encNat encBits) encBool))
    (encOut := encSilentOption encUnary) (none : Option ℕ)
  have hfCoeffs := computableInPolyTime_shiftedLinearPoly
    (fun q : SimCaller P × (ℕ × List Bool) × Bool =>
      (P.G₀.prime_order q.1.1.1.groupParameters).pos)
    hq hbound hxGuess hnone
  have hgEval := P.G₀.computableInPolyTime_evalPowers
    (P.G₀.computableInPolyTime_elemLenBound hd) hd
    ((ComputableInPolyTime.listTail encNat).comp hfCoeffs)
    ((encQDBDHIInput_powers₀_bits P).comp hxIn)
  have hg₁ := P.G₁.toFamily.computableInPolyTime_encode_generator hd
  have hpairG := P.computableInPolyTime_pairEncoded.comp (hd.prod (hgEval.prod hg₁))
  have hz := encQDBDHIInput_targetChallenge_polyTime P hxIn
  have hsmul1 := P.GT.computableInPolyTime_smul.comp
    (hd.prod ((ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul'
      hr ((ComputableInPolyTime.headD (encA := encNat) 0).comp hfCoeffs)) hq).prod hz))
  have hsmul2 := P.GT.computableInPolyTime_smul.comp (hd.prod (hr.prod hpairG))
  have hyStar := P.GT.computableInPolyTime_add.comp (hd.prod (hsmul1.prod hsmul2))
  exact hn.prod (hyStar.prod hst)

private lemma isPPTOn_dyVrfAfterChoose (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary)
    {A : VRFAdversary} (hA : A.IsPPT) :
    IsPPTOn (encProd (simCallerEnc P) (encProd (encProd encNat encBits) encBool)) encBool
      (fun q : SimCaller P × (ℕ × List Bool) × Bool =>
        dyVrfSimAfterChoose P B A q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  unfold dyVrfSimAfterChoose
  have hguessIn := computableInPolyTime_dyVrfGuessIn P hB
  let E := encProd (encProd (encProd P.encQDBDHIInput encUnary) encNat)
    (encProd (encProd encNat encBits) encBool)
  have hcond : ComputableInPolyTime
      (fun q : SimCaller P × (ℕ × List Bool) × Bool =>
        q.2.2 || !(decide (q.2.1.1 + 1 ≤ B q.1.1.1.secParam)) || !(q.2.1.1 == q.1.1.2))
      E encBool := by
    have hxStar : ComputableInPolyTime
        (fun q : SimCaller P × (ℕ × List Bool) × Bool => q.2.1.1) E encNat := by fun_prop
    have hbound' : ComputableInPolyTime
        (fun q : SimCaller P × (ℕ × List Bool) × Bool => B q.1.1.1.secParam) E encUnary := by
      fun_prop
    have hxGuess' : ComputableInPolyTime
        (fun q : SimCaller P × (ℕ × List Bool) × Bool => q.1.1.2) E encUnary := by fun_prop
    have hab : ComputableInPolyTime
        (fun q : SimCaller P × (ℕ × List Bool) × Bool => q.2.2) E encBool := by fun_prop
    have hlt := ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.binary_add' hxStar (.const 1))
      (ComputableInPolyTime.unary_to_binary.comp hbound')
    have heq := hxStar.beq (ComputableInPolyTime.unary_to_binary.comp hxGuess')
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_or' hab (ComputableInPolyTime.bool_not.comp hlt))
      (ComputableInPolyTime.bool_not.comp heq)
  have hcond' : ComputableInPolyTime
      (fun q : SimCaller P × (ℕ × List Bool) × Bool =>
        decide ((q.2.2 || !(q.2.1.1 < B q.1.1.1.secParam) || !(q.2.1.1 == q.1.1.2)) = true))
      E encBool :=
    hcond.of_enc_eq fun q => congrArg encBool (by simp only [Nat.lt_iff_add_one_le]; rfl)
  exact IsPPTOn.ite hcond' (by fun_prop) (IsPPTOn.preprocess hA.2 hguessIn)

private lemma computableInPolyTime_dyVrfSimGuard (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun q : (QDBDHIInput P × ℕ) × ℕ => dyVrfSimBad P B q.1.1 q.1.2)
      (encProd (encProd P.encQDBDHIInput encUnary) encNat) encBool := by
  unfold dyVrfSimBad
  let E := encProd (encProd P.encQDBDHIInput encUnary) encNat
  have hxIn : ComputableInPolyTime (fun q : (QDBDHIInput P × ℕ) × ℕ => q.1.1)
      E P.encQDBDHIInput := by fun_prop
  have hd : ComputableInPolyTime (fun q : (QDBDHIInput P × ℕ) × ℕ => q.1.1.groupParameters)
      E P.G₀.encDesc := by fun_prop
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hbound : ComputableInPolyTime (fun q : (QDBDHIInput P × ℕ) × ℕ => B q.1.1.secParam)
      E encUnary := by fun_prop
  have hxGuess : ComputableInPolyTime (fun q : (QDBDHIInput P × ℕ) × ℕ => q.1.2)
      E encUnary := by fun_prop
  have hnone := ComputableInPolyTime.const (encIn := E) (encOut := encSilentOption encUnary)
    (none : Option ℕ)
  have hf := computableInPolyTime_shiftedLinearPoly
    (fun q : (QDBDHIInput P × ℕ) × ℕ => (P.G₀.prime_order q.1.1.groupParameters).pos)
    hq hbound hxGuess hnone
  have hev := P.G₀.computableInPolyTime_evalPowers
    (P.G₀.computableInPolyTime_elemLenBound hd) hd hf
    ((encQDBDHIInput_powers₀_bits P).comp hxIn)
  exact ComputableInPolyTime.bool_or' (hev.beq (P.G₀.computableInPolyTime_encode_zero hd))
    ((encQDBDHIInput_leftOne_polyTime P hxIn).beq (P.G₁.computableInPolyTime_encode_zero hd))

private lemma isPPTOn_dyVrfRStep (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary)
    {A : VRFAdversary} (hA : A.IsPPT) :
    IsPPTOn (encProd P.encQDBDHIInput encUnary) encBool
      (fun p : QDBDHIInput P × ℕ => dyVrfSimWithGuess P B A p.1 p.2) := by
  have hrun := IsPPTOn.bind_pair (isPPTOn_dyVrfSimRun P hB hA.1)
    (isPPTOn_dyVrfAfterChoose P hB hA)
  have hp1 : ComputableInPolyTime (fun p : QDBDHIInput P × ℕ => p.1)
      (encProd P.encQDBDHIInput encUnary) P.encQDBDHIInput := ComputableInPolyTime.fst _ _
  have hsamp : IsPPTOn (encProd P.encQDBDHIInput encUnary) encNat
      (fun p : QDBDHIInput P × ℕ => P.G₀.sampleExp p.1.secParam p.1.groupParameters) :=
    P.G₀.isPPTOn_sampleExp
      (encQDBDHIInput_secParam_polyTime P hp1)
      (encQDBDHIInput_groupParameters_polyTime P hp1)
  let E := encProd (encProd P.encQDBDHIInput encUnary) encNat
  have hq2 : ComputableInPolyTime (fun q : (QDBDHIInput P × ℕ) × ℕ => q.2) E encNat :=
    ComputableInPolyTime.snd _ _
  have hrDet : ComputableInPolyTime
      (fun q : (QDBDHIInput P × ℕ) × ℕ => (q.1, if q.2 = 0 then 1 else q.2))
      E (simCallerEnc P) :=
    (ComputableInPolyTime.fst _ _).prod
      (ComputableInPolyTime.ite_decide (.decide_eq' hq2 (.const 0)) (.const 1) hq2)
  have hcond := computableInPolyTime_dyVrfSimGuard P hB
  have hstep : IsPPTOn E encBool
      (fun q : (QDBDHIInput P × ℕ) × ℕ =>
        dyVrfSimRunWithR P B A q.1.1 q.1.2 (if q.2 = 0 then 1 else q.2)) :=
    (IsPPTOn.cond hcond
      (ComputableInPolyTime.const (encIn := E) (encOut := encBool) false).isPPTOn
      (IsPPTOn.preprocess hrun hrDet)).congr fun _ => by
        dsimp only [dyVrfSimRunWithR]
  exact (IsPPTOn.bind_pair hsamp hstep).congr fun _ => by
    dsimp only [dyVrfSimWithGuess]

private lemma computableInPolyTime_dyVrfBoundsCond (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun x : QDBDHIInput P => !(0 < B x.secParam && B x.secParam ≤ P.G₀.order x.groupParameters))
      P.encQDBDHIInput encBool := by
  have hB' : ComputableInPolyTime (fun x : QDBDHIInput P => B x.secParam)
      P.encQDBDHIInput encUnary :=
    hB.comp (encQDBDHIInput_secParam_polyTime P ComputableInPolyTime.id')
  have hpos := ComputableInPolyTime.unary_lt' (.const 0) hB'
  have hle := ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.unary_to_binary.comp hB')
    (P.G₀.computableInPolyTime_order.comp
      (encQDBDHIInput_groupParameters_polyTime P ComputableInPolyTime.id'))
  exact (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and' hpos hle)).of_enc_eq
    fun _ => rfl

/-- The `q`-DBDHI distinguisher `dyVrfToQDBDHIDistinguisher P B A` is uniform strict PPT whenever
`B` is computable in polynomial time in unary and `A` satisfies `VRFAdversary.IsPPT`. -/
theorem dyVrfToQDBDHIDistinguisher_isPPT (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) {A : VRFAdversary} (hA : A.IsPPT) :
    (dyVrfToQDBDHIDistinguisher P B A).IsPPT := by
  unfold QDBDHIDistinguisher.IsPPT
  have hxSec : ComputableInPolyTime (fun x : QDBDHIInput P => B x.secParam - 1)
      P.encQDBDHIInput encUnary :=
    ComputableInPolyTime.unary_sub'
      (hB.comp (encQDBDHIInput_secParam_polyTime P ComputableInPolyTime.id')) (.const 1)
  have hp2 : ComputableInPolyTime (fun p : QDBDHIInput P × ℕ => p.2)
      (encProd P.encQDBDHIInput encUnary) encUnary := ComputableInPolyTime.snd _ _
  have hpB : ComputableInPolyTime (fun p : QDBDHIInput P × ℕ => B p.1.secParam)
      (encProd P.encQDBDHIInput encUnary) encUnary :=
    hB.comp (encQDBDHIInput_secParam_polyTime P (ComputableInPolyTime.fst _ _))
  have hcond2 := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_lt' hp2 hpB)
  have hguess : IsPPTOn (encProd P.encQDBDHIInput encUnary) encBool
      (fun p : QDBDHIInput P × ℕ =>
        if !(p.2 < B p.1.secParam) then pure false else dyVrfSimWithGuess P B A p.1 p.2) :=
    (IsPPTOn.cond hcond2
      (ComputableInPolyTime.const (encIn := encProd P.encQDBDHIInput encUnary)
        (encOut := encBool) false).isPPTOn
      (isPPTOn_dyVrfRStep P hB hA)).congr fun _ => rfl
  exact (IsPPTOn.cond (computableInPolyTime_dyVrfBoundsCond P hB)
    (ComputableInPolyTime.const (encIn := P.encQDBDHIInput) (encOut := encBool) false).isPPTOn
    (IsPPTOn.bind_pair (isPPTOn_sampleDyadicIndex hxSec) hguess)).congr fun _ => by
      dsimp only [dyVrfToQDBDHIDistinguisher]

/-! ### Oracle bisimulation and concrete advantage bound -/

private lemma dyVrfSimOracle_aborted_true {α : Type} (P : PairingGroupFamily) (B : ℕ → ℕ)
    (n : ℕ) (d : P.G₀.Desc) (xGuess r : ℕ) (powersWords : List (List Bool)) :
    ∀ (prog : WordOracleComp Unit α) (res : α × Bool),
      res ∈ (ProbComp.eval
        ((ProbOracleComp.runState prog
          (dyVrfSimOracle P B n d xGuess r powersWords)).run true)).support →
      res.2 = true := by
  intro prog
  induction prog using OracleComp.induction with
  | pure a =>
    intro res hres
    simp only [ProbOracleComp.runState, OracleComp.interpret_pure, StateT.run_pure,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    exact (congrArg Prod.snd hres)
  | query_bind i t ih =>
    intro res hres
    rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runState_bind] at hres
    cases i with
    | inl k =>
      have hq : ((ProbOracleComp.runState (OracleComp.query (Sum.inl k))
          (dyVrfSimOracle P B n d xGuess r powersWords)).run true) =
          (·, true) <$> ProbComp.unifFin k := by
        simp [ProbOracleComp.runState, OracleComp.interpret_query, StateT.run, StateT.lift]
      rw [StateT.run_bind, hq, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hres
      obtain ⟨x, hx, hres'⟩ := hres
      simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hx
      obtain ⟨u, _, rfl⟩ := hx
      exact ih u res hres'
    | inr req =>
      rcases req with ⟨u, reqBits⟩
      have hQ : ProbOracleComp.runState (OracleComp.query (Sum.inr (u, reqBits)))
          (dyVrfSimOracle P B n d xGuess r powersWords) =
          dyVrfSimOracle P B n d xGuess r powersWords (u, reqBits) :=
        ProbOracleComp.runState_query (u, reqBits) _
      rw [StateT.run_bind, hQ] at hres
      dsimp only [dyVrfSimOracle, StateT.run] at hres
      split_ifs at hres with hlt heq <;>
        rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hres <;>
        obtain ⟨x, hx, hres'⟩ := hres <;>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx <;>
        subst hx <;>
        exact ih _ res hres'

private lemma dyVrfSimOracle_bind_aborted_eq {α : Type} (P : PairingGroupFamily) (B : ℕ → ℕ)
    (n : ℕ) (d : P.G₀.Desc) (xGuess r : ℕ) (powersWords : List (List Bool))
    (f : α × Bool → Game) (hf : ∀ a, f (a, true) = PMF.pure false)
    (prog : WordOracleComp Unit α) :
    (ProbComp.eval
      ((ProbOracleComp.runState prog
        (dyVrfSimOracle P B n d xGuess r powersWords)).run true)).bind f =
  (PMF.pure false) := by
  ext b
  trans ((ProbComp.eval ((ProbOracleComp.runState prog
      (dyVrfSimOracle P B n d xGuess r powersWords)).run true)).bind fun _ =>
      PMF.pure false) b
  · rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun res => ?_
    by_cases hres : res ∈ (ProbComp.eval ((ProbOracleComp.runState prog
        (dyVrfSimOracle P B n d xGuess r powersWords)).run true)).support
    · have h2 := dyVrfSimOracle_aborted_true P B n d xGuess r powersWords prog res hres
      have hres_eq : res = (res.1, true) := Prod.ext rfl h2
      rw [hres_eq, hf res.1]
    · simp only [PMF.mem_support_iff, not_not] at hres
      simp [hres]
  · rw [PMF.bind_const]

private lemma dyVrfOracle_bisim_abort {α : Type} (P : PairingGroupFamily) (B : ℕ → ℕ)
    (n : ℕ) (d : P.G₀.Desc) (sk : ℕ × ℕ) (pkWord : List Bool × List Bool)
    (xGuess r : ℕ) (powersWords : List (List Bool))
    (f : α × Bool → Game) (hf : ∀ a, f (a, true) = PMF.pure false)
    (t : List Bool → WordOracleComp Unit α) (queried : List ℕ)
    (ih : ∀ a queried aborted, aborted = decide (xGuess ∈ queried) →
      (ProbComp.eval ((ProbOracleComp.runState (t a) (dyVrfOracle P B n d sk pkWord)).run
          queried)).bind (fun res => f (res.1, decide (xGuess ∈ res.2))) =
        (ProbComp.eval ((ProbOracleComp.runState (t a)
          (dyVrfSimOracle P B n d xGuess r powersWords)).run aborted)).bind f) :
    (ProbComp.eval
      ((match dyWordEvalWithProof P d sk pkWord xGuess with
        | some out => pure (encProd encBits encBits out, xGuess :: queried)
        | none => pure ([], xGuess :: queried) : ProbComp _) >>= fun x =>
        (ProbOracleComp.runState (t x.1) (dyVrfOracle P B n d sk pkWord)).run x.2)).bind
      (fun res => f (res.1, decide (xGuess ∈ res.2))) =
      (ProbComp.eval ((pure ([], true) : ProbComp _) >>= fun x =>
        (ProbOracleComp.runState (t x.1)
          (dyVrfSimOracle P B n d xGuess r powersWords)).run x.2)).bind f := by
  have hL : ∀ ans, (ProbComp.eval ((pure (ans, xGuess :: queried) : ProbComp _) >>= fun x =>
      (ProbOracleComp.runState (t x.1) (dyVrfOracle P B n d sk pkWord)).run x.2)).bind
      (fun res => f (res.1, decide (xGuess ∈ res.2))) = PMF.pure false := fun ans => by
    simp only [pure_bind, ih ans (xGuess :: queried) true (by simp)]
    exact dyVrfSimOracle_bind_aborted_eq P B n d xGuess r powersWords f hf (t ans)
  have hR : (ProbComp.eval ((pure ([], true) : ProbComp _) >>= fun x =>
      (ProbOracleComp.runState (t x.1)
        (dyVrfSimOracle P B n d xGuess r powersWords)).run x.2)).bind f = PMF.pure false := by
    simp only [pure_bind]
    exact dyVrfSimOracle_bind_aborted_eq P B n d xGuess r powersWords f hf (t [])
  cases dyWordEvalWithProof P d sk pkWord xGuess with
  | none =>
    simp only [pure_bind] at hL hR ⊢
    rw [hL [], hR]
  | some out =>
    simp only [pure_bind] at hL hR ⊢
    rw [hL (encProd encBits encBits out), hR]

private lemma runState_dyVrfOracle_bisim {α : Type} (P : PairingGroupFamily) (B : ℕ → ℕ)
    (n : ℕ) (d : P.G₀.Desc) (sk : ℕ × ℕ) (pkWord : List Bool × List Bool)
    (xGuess r : ℕ) (powersWords : List (List Bool))
    (hreply : ∀ xq < B n, xq ≠ xGuess →
      (match dyWordEvalWithProof P d sk pkWord xq with
      | some out => encProd encBits encBits out
      | none => []) = dyVrfSimReply P B n d xGuess r powersWords xq)
    (f : α × Bool → Game) (hf : ∀ a, f (a, true) = PMF.pure false) :
    ∀ (prog : WordOracleComp Unit α) (queried : List ℕ) (aborted : Bool),
      aborted = decide (xGuess ∈ queried) →
      (ProbComp.eval
        ((ProbOracleComp.runState prog (dyVrfOracle P B n d sk pkWord)).run queried)).bind
        (fun res => f (res.1, decide (xGuess ∈ res.2))) =
      (ProbComp.eval
        ((ProbOracleComp.runState prog
          (dyVrfSimOracle P B n d xGuess r powersWords)).run aborted)).bind f := by
  intro prog
  induction prog using OracleComp.induction with
  | pure a =>
    intro queried aborted hab
    simp [ProbOracleComp.runState, hab]
  | query_bind i t ih =>
    intro queried aborted hab
    rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runState_bind, ProbOracleComp.runState_bind]
    cases i with
    | inl k =>
      have hL : ((ProbOracleComp.runState (OracleComp.query (Sum.inl k))
          (dyVrfOracle P B n d sk pkWord)).run queried) =
          (·, queried) <$> ProbComp.unifFin k := by
        simp only [ProbOracleComp.runState, OracleComp.interpret_query, StateT.run, StateT.lift,
          Functor.map, bind_pure_comp]
      have hR : ((ProbOracleComp.runState (OracleComp.query (Sum.inl k))
          (dyVrfSimOracle P B n d xGuess r powersWords)).run aborted) =
          (·, aborted) <$> ProbComp.unifFin k := by
        simp only [ProbOracleComp.runState, OracleComp.interpret_query, StateT.run, StateT.lift,
          Functor.map, bind_pure_comp]
      simp only [StateT.run_bind, hL, hR, pmf_norm]
      congr 1; funext u
      exact ih u queried aborted hab
    | inr req =>
      rcases req with ⟨u, reqBits⟩
      have hQ1 : ProbOracleComp.runState (OracleComp.query (Sum.inr (u, reqBits)))
          (dyVrfOracle P B n d sk pkWord) = dyVrfOracle P B n d sk pkWord (u, reqBits) :=
        ProbOracleComp.runState_query (u, reqBits) (dyVrfOracle P B n d sk pkWord)
      have hQ2 : ProbOracleComp.runState (OracleComp.query (Sum.inr (u, reqBits)))
          (dyVrfSimOracle P B n d xGuess r powersWords) =
          dyVrfSimOracle P B n d xGuess r powersWords (u, reqBits) :=
        ProbOracleComp.runState_query (u, reqBits)
          (dyVrfSimOracle P B n d xGuess r powersWords)
      simp only [StateT.run_bind, hQ1, hQ2]
      dsimp only [StateT.run, dyVrfOracle, dyVrfSimOracle]
      by_cases hlt : ofBits reqBits < B n
      · by_cases heq : ofBits reqBits = xGuess
        · have hxlt : xGuess < B n := heq ▸ hlt
          simp only [hxlt, ↓reduceIte, heq, beq_self_eq_true]
          exact dyVrfOracle_bisim_abort P B n d sk pkWord xGuess r powersWords f hf t queried ih
        · have hbeq : (ofBits reqBits == xGuess) = false := beq_eq_false_iff_ne.mpr heq
          have hab' : aborted = decide (xGuess ∈ ofBits reqBits :: queried) := by
            simp [hab, Ne.symm heq]
          have hr := hreply (ofBits reqBits) hlt heq
          cases hopt : dyWordEvalWithProof P d sk pkWord (ofBits reqBits) <;>
            rw [hopt] at hr <;>
            simp only [hlt, ↓reduceIte, hbeq, Bool.false_eq_true, pure_bind, hr] <;>
            exact ih (dyVrfSimReply P B n d xGuess r powersWords (ofBits reqBits))
              (ofBits reqBits :: queried) aborted hab'
      · simp only [hlt, ↓reduceIte, pure_bind]
        exact ih [] queried aborted hab

private noncomputable def dyVrfCoreBody (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal useWordEval : Bool)
    (xGuess? : Option ℕ) (outerBad : Bool) (δ s : ZMod (P.G₀.order d)) : Game :=
  let q := P.G₀.order d
  if outerBad then
    PMF.pure false
  else
    let pkWord :=
      (P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d))
    let inWord := encProd P.G₀.encDesc (encProd encBits encBits) (d, pkWord)
    (ProbComp.eval ((ProbOracleComp.runState (A.choose n inWord)
      (dyVrfOracle P B n d (δ.val, s.val) pkWord)).run [])).bind fun res =>
      let badRes := !(res.1.1 < B n) || decide (res.1.1 ∈ res.2) ||
        match xGuess? with
        | none => false
        | some xGuess => !(res.1.1 == xGuess)
      if badRes then
        PMF.pure false
      else if useWordEval then
        match dyWordEvalWithProof P d (δ.val, s.val) pkWord res.1.1 with
        | none => PMF.pure false
        | some (yStarWord, _) =>
          if isReal then ProbComp.eval (A.guess n (yStarWord, res.1.2))
          else (PMF.uniformOfFintype (ZMod q)).bind fun β =>
            ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d), res.1.2))
      else if isReal then
        let yStar := (dyParams P d (δ • P.G₀.generator d)).eval s (res.1.1 : ZMod q)
        ProbComp.eval (A.guess n (P.GT.encode d yStar, res.1.2))
      else
        (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d), res.1.2))

private noncomputable def dyVrfCoreGame (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (δ₀ s : ZMod (P.G₀.order d)) : Game :=
  dyVrfCoreBody P B A n d isReal false none
    (decide (∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0))
    (if δ₀ = 0 then 1 else δ₀) s

private noncomputable def dyVrfCoreMid (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (δ₀ s : ZMod (P.G₀.order d)) : Game :=
  dyVrfCoreBody P B A n d isReal true none false (if δ₀ = 0 then 1 else δ₀) s

private lemma dyVrfInner_eq_sampleExp_mid (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) :
    ((ProbComp.eval (dyWordKeyGen P n d)).bind fun kp =>
      let inWord := encProd P.G₀.encDesc (encProd encBits encBits) (d, kp.2)
      (ProbComp.eval ((ProbOracleComp.runState (A.choose n inWord)
        (dyVrfOracle P B n d kp.1 kp.2)).run [])).bind fun res =>
        if !(res.1.1 < B n) || decide (res.1.1 ∈ res.2) then
          PMF.pure false
        else
          match dyWordEvalWithProof P d kp.1 kp.2 res.1.1 with
          | none => PMF.pure false
          | some (yStarWord, _) =>
            if isReal then ProbComp.eval (A.guess n (yStarWord, res.1.2))
            else (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
              ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d), res.1.2))) =
    (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δRaw =>
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun sRaw =>
        if δRaw < P.G₀.order d ∧ sRaw < P.G₀.order d then
          dyVrfCoreMid P B A n d isReal (δRaw : ZMod (P.G₀.order d)) (sRaw : ZMod (P.G₀.order d))
        else PMF.pure false := by
  let q := P.G₀.order d
  simp only [dyWordKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun δRaw hδ =>
    Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun sRaw hs => ?_
  have hδlt := P.G₀.lt_order_of_mem_support_sampleExp hδ
  have hslt := P.G₀.lt_order_of_mem_support_sampleExp hs
  have hδz : ((if δRaw = 0 then 1 else δRaw : ℕ) : ZMod q) =
      if (δRaw : ZMod q) = 0 then 1 else (δRaw : ZMod q) := by
    by_cases h0 : δRaw = 0
    · simp [h0]
    · have h0z : (δRaw : ZMod q) ≠ 0 := by
        intro hzero
        rw [ZMod.natCast_eq_zero_iff] at hzero
        exact h0 (Nat.eq_zero_of_dvd_of_lt hzero hδlt)
      simp [h0, h0z]
  have hval1 : (if (δRaw : ZMod q) = 0 then (1 : ZMod q) else (δRaw : ZMod q)).val =
      if δRaw = 0 then 1 else δRaw := by
    rw [← hδz, ZMod.val_natCast, Nat.mod_eq_of_lt]
    split_ifs
    · exact (P.G₀.prime_order d).one_lt
    · exact hδlt
  have hval2 : (sRaw : ZMod q).val = sRaw := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hslt]
  simp only [hδlt, hslt, and_self, ↓reduceIte, dyVrfCoreMid, dyVrfCoreBody, Bool.false_eq_true,
    Bool.or_false, hval1, hval2, P.G₀.smul_encode, P.G₁.smul_encode, hδz]

private lemma dyVrfMid_core_advantage_le (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ₀ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          dyVrfCoreMid P B A n d isReal δ₀ s)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ₀ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          dyVrfCoreGame P B A n d isReal δ₀ s) ≤
      (B n : ℝ≥0) / P.G₀.order d := by
  let q := P.G₀.order d
  rw [Game.advantage_bind_comm, Game.advantage_comm _ ((PMF.uniformOfFintype (ZMod q)).bind _),
    Game.advantage_bind_comm, Game.advantage_comm]
  let bad : Finset (ZMod q) := (Finset.range (B n)).image fun j : ℕ => -(j : ZMod q)
  have hbad_card : bad.card ≤ B n := (Finset.card_image_le).trans (by simp)
  refine Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod q)) _ _ fun δ₀ => ?_
  have hagree : ∀ s, s ∉ bad →
      dyVrfCoreMid P B A n d isReal δ₀ s = dyVrfCoreGame P B A n d isReal δ₀ s := by
    intro s hs
    have hnobad : ¬ ∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0 := by
      rintro ⟨j, hj, hzero⟩
      exact hs (Finset.mem_image.mpr ⟨j, hj, (eq_neg_of_add_eq_zero_left hzero).symm⟩)
    dsimp only [dyVrfCoreMid, dyVrfCoreGame, dyVrfCoreBody]
    simp only [hnobad, decide_false, Bool.false_eq_true, reduceIte]
    congr 1; funext res
    by_cases hres : !(res.1.1 < B n) || decide (res.1.1 ∈ res.2)
    · simp [hres]
    · have hlt : res.1.1 < B n := by
        by_contra hnot
        simp [hnot] at hres
      have hne : s + (res.1.1 : ZMod q) ≠ 0 :=
        fun h => hnobad ⟨res.1.1, Finset.mem_range.mpr hlt, h⟩
      have hev := dyWordEvalWithProof_eq_evalWithProof P d
        ((if δ₀ = 0 then (1 : ZMod q) else δ₀).val, s.val)
        ((if δ₀ = 0 then (1 : ZMod q) else δ₀) • P.G₀.generator d)
        (P.G₁.encode d (s • P.G₁.generator d)) res.1.1
      rw [ZMod.natCast_zmod_val] at hev
      simp only [hres, Bool.or_false, Bool.false_eq_true, reduceIte]
      change (match dyWordEvalWithProof P d
            ((if δ₀ = 0 then (1 : ZMod q) else δ₀).val, s.val)
            (P.G₀.encode d ((if δ₀ = 0 then (1 : ZMod q) else δ₀) • P.G₀.generator d),
              P.G₁.encode d (s • P.G₁.generator d)) res.1.1 with
          | none => PMF.pure false
          | some (yStarWord, _) => _) = _
      rw [hev]
      dsimp only [Params.evalWithProof]
      simp only [hne, ↓reduceIte, Option.map_some]
  refine (Game.advantage_bind_uniformOfFintype_of_notMem_le bad _ _ hagree).trans ?_
  rw [ZMod.card]
  exact NNReal.coe_le_coe.mp (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbad_card)
    (Nat.cast_nonneg _))

private lemma dyVrfInner_core_advantage_le (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) :
    Game.advantage
      ((ProbComp.eval (dyWordKeyGen P n d)).bind fun kp =>
        let inWord := encProd P.G₀.encDesc (encProd encBits encBits) (d, kp.2)
        (ProbComp.eval ((ProbOracleComp.runState (A.choose n inWord)
          (dyVrfOracle P B n d kp.1 kp.2)).run [])).bind fun res =>
          if !(res.1.1 < B n) || decide (res.1.1 ∈ res.2) then
            PMF.pure false
          else
            match dyWordEvalWithProof P d kp.1 kp.2 res.1.1 with
            | none => PMF.pure false
            | some (yStarWord, _) =>
              if isReal then ProbComp.eval (A.guess n (yStarWord, res.1.2))
              else (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
                ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d), res.1.2)))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ₀ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          dyVrfCoreGame P B A n d isReal δ₀ s) ≤
      2 / 2 ^ n + (B n : ℝ≥0) / P.G₀.order d := by
  let q := P.G₀.order d
  let lhs : Game := (ProbComp.eval (dyWordKeyGen P n d)).bind fun kp =>
    let inWord := encProd P.G₀.encDesc (encProd encBits encBits) (d, kp.2)
    (ProbComp.eval ((ProbOracleComp.runState (A.choose n inWord)
      (dyVrfOracle P B n d kp.1 kp.2)).run [])).bind fun res =>
      if !(res.1.1 < B n) || decide (res.1.1 ∈ res.2) then
        PMF.pure false
      else
        match dyWordEvalWithProof P d kp.1 kp.2 res.1.1 with
        | none => PMF.pure false
        | some (yStarWord, _) =>
          if isReal then ProbComp.eval (A.guess n (yStarWord, res.1.2))
          else (PMF.uniformOfFintype (ZMod q)).bind fun β =>
            ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d), res.1.2))
  let unifMid : Game := (PMF.uniformOfFintype (ZMod q)).bind fun δ₀ =>
    (PMF.uniformOfFintype (ZMod q)).bind fun s => dyVrfCoreMid P B A n d isReal δ₀ s
  have heq2 :
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun δRaw =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun sRaw =>
          if δRaw < q ∧ sRaw < q then dyVrfCoreMid P B A n d isReal (δRaw : ZMod q) (sRaw : ZMod q)
          else PMF.pure false) =
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun δRaw =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun sRaw =>
          dyVrfCoreMid P B A n d isReal (δRaw : ZMod q) (sRaw : ZMod q)) := by
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun δRaw hδ =>
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun sRaw hs => ?_
    have hδlt : δRaw < q := P.G₀.lt_order_of_mem_support_sampleExp hδ
    have hslt : sRaw < q := P.G₀.lt_order_of_mem_support_sampleExp hs
    simp [hδlt, hslt]
  have h1 : Game.advantage lhs unifMid ≤ 2 / 2 ^ n := by
    dsimp only [lhs, unifMid]
    rw [dyVrfInner_eq_sampleExp_mid, heq2]
    exact P.G₀.advantage_bind_sampleExp_pair_le n d (dyVrfCoreMid P B A n d isReal)
  exact (Game.advantage_triangle lhs unifMid _).trans
    (add_le_add h1 (dyVrfMid_core_advantage_le P B A n d isReal))

private lemma shiftedLinearPoly_const_ne_zero {q : ℕ} [Fact q.Prime] {bound xGuess : ℕ}
    (hbound : bound ≤ q) (hx : xGuess < bound) :
    (((shiftedLinearPoly q bound xGuess none).headD 0 : ℕ) : ZMod q) ≠ 0 := by
  let l := shiftedLinearPoly q bound xGuess none
  have hev := evalCoeffList_shiftedLinearPoly_none bound xGuess 0 (q := q)
  have hsplit : Polynomial.evalCoeffList (0 : ZMod q) (l.map Nat.cast) =
      (l.headD 0 : ZMod q) := by
    rw [Polynomial.evalCoeffList_headD_add_tail, zero_mul, add_zero]
    cases l <;> simp
  rw [show shiftedLinearPoly q bound xGuess none = l from rfl, hsplit] at hev
  rw [hev, Finset.prod_ne_zero_iff]
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [zero_add, sub_ne_zero, ne_eq, ZMod.natCast_eq_natCast_iff']
  have hjlt : j.val < q := lt_of_lt_of_le j.isLt hbound
  have hxlt : xGuess < q := lt_of_lt_of_le hx hbound
  rw [Nat.mod_eq_of_lt hjlt, Nat.mod_eq_of_lt hxlt]
  exact hj

private noncomputable def dyVrfCoreUnif (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (δ s : ZMod (P.G₀.order d)) : Game :=
  let q := P.G₀.order d
  dyVrfCoreBody P B A n d isReal false none
    (!(B n ≤ q) || decide (δ = 0) || decide (∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0))
    δ s

private lemma dyVrfCore_unif_advantage_le (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (hpos : 0 < B n) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ₀ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          dyVrfCoreGame P B A n d isReal δ₀ s)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          dyVrfCoreUnif P B A n d isReal δ s) ≤
      (B n : ℝ≥0) / P.G₀.order d := by
  let q := P.G₀.order d
  by_cases hBq : B n ≤ q
  · refine (Game.advantage_bind_uniformOfFintype_of_notMem_le {0} _ _ ?_).trans ?_
    · intro δ hδ
      simp only [Finset.mem_singleton] at hδ
      congr 1; funext s
      dsimp only [dyVrfCoreGame, dyVrfCoreUnif, q]
      simp [show B n ≤ P.G₀.order d from hBq, hδ]
    · simp only [Finset.card_singleton, Nat.cast_one, ZMod.card]
      have h1B : (1 : ℝ) ≤ (B n : ℝ) := by exact_mod_cast hpos
      exact NNReal.coe_le_coe.mp (div_le_div_of_nonneg_right h1B (Nat.cast_nonneg _))
  · refine (Game.advantage_le_one _ _).trans ?_
    have hqle : (q : ℝ) ≤ (B n : ℝ) := by exact_mod_cast (by omega : q ≤ B n)
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (P.G₀.prime_order d).pos
    exact NNReal.coe_le_coe.mp ((le_div_iff₀ hqpos).mpr (by simpa using hqle))

private noncomputable def dyVrfCoreUnifAtGuess (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (xGuess : ℕ)
    (δ s : ZMod (P.G₀.order d)) : Game :=
  let q := P.G₀.order d
  dyVrfCoreBody P B A n d isReal false (some xGuess)
    (!(B n ≤ q) || decide (δ = 0) || decide (∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0))
    δ s

private lemma natCast_ite_val_eq_ite {q : ℕ} [Fact q.Prime] (r₀ : ZMod q) :
    ((if r₀.val = 0 then 1 else r₀.val : ℕ) : ZMod q) = if r₀ = 0 then 1 else r₀ := by
  by_cases h0 : r₀ = 0
  · simp [h0]
  · have hv0 : r₀.val ≠ 0 := fun hv => h0 (by rw [← ZMod.natCast_zmod_val r₀, hv]; simp)
    simp [h0, hv0]

private lemma uniform_zmod_nonzero_mul_advantage_le {q : ℕ} [Fact q.Prime] {fα : ZMod q}
    (hfα : fα ≠ 0) (g : ZMod q → Game) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod q)).bind fun r₀ => g ((if r₀ = 0 then 1 else r₀) * fα))
      ((PMF.uniformOfFintype (ZMod q)).bind g) ≤ (q : ℝ≥0)⁻¹ := by
  have h1 :
      Game.advantage
        ((PMF.uniformOfFintype (ZMod q)).bind fun r₀ => g ((if r₀ = 0 then 1 else r₀) * fα))
        ((PMF.uniformOfFintype (ZMod q)).bind fun r₀ => g (r₀ * fα)) ≤
        (({0} : Finset (ZMod q)).card : ℝ≥0) / q := by
    have h := Game.advantage_bind_uniformOfFintype_of_notMem_le {0}
      (fun r₀ => g ((if r₀ = 0 then 1 else r₀) * fα))
      (fun r₀ => g (r₀ * fα))
      fun r₀ hr₀ => by
        simp only [Finset.mem_singleton] at hr₀
        simp [hr₀]
    rwa [ZMod.card] at h
  have h2 :
      ((PMF.uniformOfFintype (ZMod q)).bind fun r₀ => g (r₀ * fα)) =
        (PMF.uniformOfFintype (ZMod q)).bind g :=
    Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.mulRight₀ fα hfα) g
  rw [h2] at h1
  simpa [one_div] using h1

private lemma uniform_zmod_bind_comm3 {q : ℕ} [NeZero q] (f : ZMod q → ZMod q → ZMod q → Game) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b =>
        (PMF.uniformOfFintype (ZMod q)).bind fun c => f a b c) =
    (PMF.uniformOfFintype (ZMod q)).bind fun b =>
      (PMF.uniformOfFintype (ZMod q)).bind fun c =>
        (PMF.uniformOfFintype (ZMod q)).bind fun a => f a b c := by
  rw [PMF.bind_comm]
  congr 1; funext b
  exact PMF.bind_comm _ _ _

private lemma shiftedLinearPoly_bad_iff {q : ℕ} [Fact q.Prime] {bound xGuess : ℕ}
    (hx : xGuess < bound) (s : ZMod q) :
    (Polynomial.evalCoeffList (s + (xGuess : ZMod q))
        ((shiftedLinearPoly q bound xGuess none).map Nat.cast) = 0 ∨
      s + (xGuess : ZMod q) = 0) ↔
      ∃ j ∈ Finset.range bound, s + (j : ZMod q) = 0 := by
  rw [evalCoeffList_shiftedLinearPoly_none, Finset.prod_eq_zero_iff]
  constructor
  · rintro (⟨j, hj, hzero⟩ | hzero)
    · exact ⟨j.val, Finset.mem_range.mpr j.isLt, by simpa [add_assoc] using hzero⟩
    · exact ⟨xGuess, Finset.mem_range.mpr hx, hzero⟩
  · rintro ⟨j, hj, hzero⟩
    rw [Finset.mem_range] at hj
    by_cases hjeq : j = xGuess
    · exact Or.inr (hjeq ▸ hzero)
    · refine Or.inl ⟨⟨j, hj⟩, by simp [hjeq], ?_⟩
      simpa [add_assoc] using hzero

private lemma dyVrfSimReply_eq_wordEval (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (n : ℕ) (d : P.G₀.Desc) (hdeg : B n ≤ degree n) {xGuess xq r : ℕ}
    (_hx : xGuess < B n) (hxq : xq < B n) (hne : xq ≠ xGuess) (s : ZMod (P.G₀.order d))
    (hnobad : ¬ ∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0) :
    let q := P.G₀.order d
    let α := s + (xGuess : ZMod q)
    let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
    let powersWords := powers₀.map (P.G₀.encode d)
    let fα := Polynomial.evalCoeffList α ((shiftedLinearPoly q (B n) xGuess none).map Nat.cast)
    let δ : ZMod q := (r : ZMod q) * fα
    (match dyWordEvalWithProof P d (δ.val, s.val)
        (P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d)) xq with
    | some out => encProd encBits encBits out
    | none => []) = dyVrfSimReply P B n d xGuess r powersWords xq := by
  intro q α powers₀ powersWords fα δ
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hne0 : s + (xq : ZMod q) ≠ 0 :=
    fun h => hnobad ⟨xq, Finset.mem_range.mpr hxq, h⟩
  have hev := dyWordEvalWithProof_eq_evalWithProof P d (δ.val, s.val)
    (δ • P.G₀.generator d) (P.G₁.encode d (s • P.G₁.generator d)) xq
  rw [ZMod.natCast_zmod_val] at hev
  dsimp only [Params.evalWithProof] at hev
  simp only [hne0, ↓reduceIte, Option.map_some] at hev
  rw [hev]
  dsimp only [dyVrfSimReply, dyParams, Params.proof, Params.eval, Params.target]
  have hlen : (shiftedLinearPoly q (B n) xGuess (some (min (B n) xq))).length ≤ degree n + 1 :=
    (length_shiftedLinearPoly_le q (B n) xGuess _).trans (Nat.succ_le_succ hdeg)
  have hmin : min (B n) xq = xq := Nat.min_eq_right hxq.le
  have hevalP : P.G₀.evalPowers (P.G₀.elemLenBound d) d
      (shiftedLinearPoly q (B n) xGuess (some (min (B n) xq))) powersWords =
      P.G₀.encode d ((Polynomial.evalCoeffList α
        ((shiftedLinearPoly q (B n) xGuess (some xq)).map Nat.cast)) • P.G₀.generator d) := by
    rw [hmin]
    exact P.G₀.evalPowers_ofFn (P.G₀.elemLenBound d) d
      (P.G₀.length_encode_le_elemLenBound d) α (P.G₀.generator d) (degree n + 1) _ (hmin ▸ hlen)
  have hqα : (s + (xq : ZMod q)) *
      Polynomial.evalCoeffList α ((shiftedLinearPoly q (B n) xGuess (some xq)).map Nat.cast) =
      fα := by
    simpa [α, add_assoc] using evalCoeffList_shiftedLinearPoly_some (q := q) hxq hne α
  have hinv : Polynomial.evalCoeffList α
      ((shiftedLinearPoly q (B n) xGuess (some xq)).map Nat.cast) = fα * (s + (xq : ZMod q))⁻¹ :=
    eq_mul_inv_iff_mul_eq₀ hne0 |>.mpr (by rw [mul_comm, hqα])
  have hpi : P.G₀.smul (d, r, P.G₀.evalPowers (P.G₀.elemLenBound d) d
      (shiftedLinearPoly q (B n) xGuess (some (min (B n) xq))) powersWords) =
      P.G₀.encode d ((s + (xq : ZMod q))⁻¹ • (δ • P.G₀.generator d)) := by
    rw [hevalP, P.G₀.smul_encode, smul_smul, smul_smul, hinv]
    congr 1
    dsimp only [δ]
    ring_nf
  rw [hpi, P.pairEncoded_encode]
  simp only [LinearMap.map_smul, LinearMap.smul_apply]

private noncomputable def qDbdhiCore (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (xGuess r : ℕ)
    (α β : ZMod (P.G₀.order d)) : Game :=
  let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
  let z := if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d
  ProbComp.eval (dyVrfSimRunWithR P B A ⟨n, d, powers₀, α • P.G₁.generator d, z⟩ xGuess r)

private lemma pairGWord_shiftedLinearPoly_tail (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (n : ℕ) (d : P.G₀.Desc) (hdeg : B n ≤ degree n) {xGuess : ℕ}
    (α : ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
    let powersWords := powers₀.map (P.G₀.encode d)
    let fCoeffs := shiftedLinearPoly q (B n) xGuess none
    P.pairEncoded (d, P.G₀.evalPowers (P.G₀.elemLenBound d) d fCoeffs.tail powersWords,
      P.G₁.encode d (P.G₁.generator d)) =
      P.GT.encode d ((Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast)) •
        P.GT.generator d) := by
  intro q powers₀ powersWords fCoeffs
  have hlen : fCoeffs.tail.length ≤ degree n + 1 := by
    rw [List.length_tail]
    exact (Nat.sub_le _ 1).trans ((length_shiftedLinearPoly_le q (B n) xGuess none).trans
      (Nat.succ_le_succ hdeg))
  have hg : P.G₀.evalPowers (P.G₀.elemLenBound d) d fCoeffs.tail powersWords =
      P.G₀.encode d ((Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast)) •
        P.G₀.generator d) :=
    P.G₀.evalPowers_ofFn (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d)
      α (P.G₀.generator d) (degree n + 1) fCoeffs.tail hlen
  rw [hg, P.pairEncoded_encode, LinearMap.map_smul, LinearMap.smul_apply, P.pair_generator]

private lemma qDbdhiCore_challenge_real (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (n : ℕ) (d : P.G₀.Desc) (hdeg : B n ≤ degree n) {xGuess r : ℕ}
    (s : ZMod (P.G₀.order d)) (hα0 : s + (xGuess : ZMod (P.G₀.order d)) ≠ 0) :
    let q := P.G₀.order d
    let α := s + (xGuess : ZMod q)
    let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
    let x : QDBDHIInput P := ⟨n, d, powers₀, α • P.G₁.generator d, α⁻¹ • P.GT.generator d⟩
    let fα := Polynomial.evalCoeffList α
      ((shiftedLinearPoly q (B n) xGuess none).map Nat.cast)
    let δ : ZMod q := (r : ZMod q) * fα
    dyVrfSimChallengeWord P B x xGuess r =
      P.GT.encode d ((dyParams P d (δ • P.G₀.generator d)).eval s (xGuess : ZMod q)) := by
  intro q α powers₀ x fα δ
  dsimp only [dyVrfSimChallengeWord, x]
  rw [pairGWord_shiftedLinearPoly_tail P n d hdeg α, P.GT.smul_encode, P.GT.smul_encode,
    P.GT.add_encode, smul_smul, smul_smul, ← add_smul]
  dsimp only [dyParams, Params.eval, Params.target]
  rw [LinearMap.map_smul, LinearMap.smul_apply, P.pair_generator, smul_smul]
  congr 2
  rw [ZMod.natCast_mod, Nat.cast_mul, mul_assoc, ← mul_add]
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hα0' : α ≠ 0 := hα0
  let fCoeffs := shiftedLinearPoly q (B n) xGuess none
  have hheadD : (fCoeffs.map (Nat.cast : ℕ → ZMod q)).headD 0 = (fCoeffs.headD 0 : ZMod q) := by
    cases fCoeffs
    · simp
    · rfl
  have htail : (fCoeffs.map (Nat.cast : ℕ → ZMod q)).tail = fCoeffs.tail.map Nat.cast := by
    cases fCoeffs
    · rfl
    · rfl
  have hs : Polynomial.evalCoeffList α (fCoeffs.map (Nat.cast : ℕ → ZMod q)) =
      (fCoeffs.headD 0 : ZMod q) + α * Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast) := by
    rw [← hheadD, ← htail]
    exact Polynomial.evalCoeffList_headD_add_tail α (fCoeffs.map (Nat.cast : ℕ → ZMod q))
  have hhead : (fCoeffs.headD 0 : ZMod q) * α⁻¹ +
      Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast) = fα * α⁻¹ := by
    calc (fCoeffs.headD 0 : ZMod q) * α⁻¹ +
          Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast)
        = ((fCoeffs.headD 0 : ZMod q) +
            α * Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast)) * α⁻¹ := by
          rw [add_mul, mul_comm α _, mul_assoc, mul_inv_cancel₀ hα0', mul_one]
      _ = fα * α⁻¹ := by rw [← hs]
  rw [hhead]
  dsimp only [δ, α]
  ring

private lemma qDbdhiCore_challenge_random (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (hBq : B n ≤ P.G₀.order d)
    (hdeg : B n ≤ degree n) {xGuess r : ℕ} (hx : xGuess < B n)
    (hr0 : (r : ZMod (P.G₀.order d)) ≠ 0) (α : ZMod (P.G₀.order d)) (stateWord : List Bool) :
    let q := P.G₀.order d
    let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
    (PMF.uniformOfFintype (ZMod q)).bind (fun β =>
      ProbComp.eval (A.guess n
        (dyVrfSimChallengeWord P B ⟨n, d, powers₀, α • P.G₁.generator d, β • P.GT.generator d⟩
          xGuess r, stateWord))) =
    (PMF.uniformOfFintype (ZMod q)).bind fun β =>
      ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d), stateWord)) := by
  intro q powers₀
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  let fCoeffs := shiftedLinearPoly q (B n) xGuess none
  have hpair := pairGWord_shiftedLinearPoly_tail P n d hdeg (xGuess := xGuess) α
  have hf0 : ((fCoeffs.headD 0 : ℕ) : ZMod q) ≠ 0 := shiftedLinearPoly_const_ne_zero hBq hx
  have hcoeff : ((r * fCoeffs.headD 0 : ℕ) : ZMod q) ≠ 0 := by
    rw [Nat.cast_mul]; exact mul_ne_zero hr0 hf0
  let e : Equiv.Perm (ZMod q) := (Equiv.mulLeft₀ _ hcoeff).trans
    (Equiv.addRight ((r : ZMod q) * Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast)))
  have heq :
      ((PMF.uniformOfFintype (ZMod q)).bind fun β =>
        ProbComp.eval (A.guess n (dyVrfSimChallengeWord P B
          ⟨n, d, powers₀, α • P.G₁.generator d, β • P.GT.generator d⟩ xGuess r, stateWord))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun β =>
        ProbComp.eval (A.guess n (P.GT.encode d ((e β) • P.GT.generator d), stateWord)) := by
    congr 1; funext β
    dsimp only [dyVrfSimChallengeWord, e, Equiv.coe_trans, Function.comp_apply,
      Equiv.mulLeft₀_apply]
    change ProbComp.eval (A.guess n (P.GT.add (d, P.GT.smul (d, (r * fCoeffs.headD 0) % q,
        P.GT.encode d (β • P.GT.generator d)),
        P.GT.smul (d, r, P.pairEncoded (d, _, _))), stateWord)) =
      ProbComp.eval (A.guess n (P.GT.encode d
        ((((r * fCoeffs.headD 0 : ℕ) : ZMod q) * β +
          (r : ZMod q) * Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast)) •
        P.GT.generator d), stateWord))
    rw [hpair, P.GT.smul_encode, P.GT.smul_encode, P.GT.add_encode, smul_smul, smul_smul,
      ← add_smul, ZMod.natCast_mod]
  rw [heq]
  exact Cslib.Probability.PMF.uniformOfFintype_bind_equiv e
    (fun β => ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d), stateWord)))

private lemma qDbdhiCore_postChoose_bisim_eq (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (hBq : B n ≤ P.G₀.order d) (hdeg : B n ≤ degree n) {xGuess r : ℕ} (hx : xGuess < B n)
    (hr0 : (r : ZMod (P.G₀.order d)) ≠ 0) (s : ZMod (P.G₀.order d))
    (hα0 : s + (xGuess : ZMod (P.G₀.order d)) ≠ 0)
    (res : (ℕ × List Bool) × List ℕ) :
    let q := P.G₀.order d
    let α := s + (xGuess : ZMod q)
    let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
    let fα := Polynomial.evalCoeffList α ((shiftedLinearPoly q (B n) xGuess none).map Nat.cast)
    let δ : ZMod q := (r : ZMod q) * fα
    (if decide (xGuess ∈ res.2) || !(res.1.1 < B n) || !(res.1.1 == xGuess) then PMF.pure false
     else (PMF.uniformOfFintype (ZMod q)).bind fun β =>
       let z := if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d
       ProbComp.eval (A.guess n
         (dyVrfSimChallengeWord P B ⟨n, d, powers₀, α • P.G₁.generator d, z⟩ xGuess r,
           res.1.2))) =
    (if !(res.1.1 < B n) || decide (res.1.1 ∈ res.2) || !(res.1.1 == xGuess) then
      PMF.pure false
     else if isReal then
       let yStar := (dyParams P d (δ • P.G₀.generator d)).eval s (res.1.1 : ZMod q)
       ProbComp.eval (A.guess n (P.GT.encode d yStar, res.1.2))
     else
       (PMF.uniformOfFintype (ZMod q)).bind fun β =>
         ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d), res.1.2))) := by
  intro q α powers₀ fα δ
  rcases eq_or_ne res.1.1 xGuess with hxEq | hxNe
  · rw [hxEq]
    by_cases hmem : xGuess ∈ res.2
    · simp [hx, hmem]
    · simp only [hx, decide_true, Bool.not_true, hmem, decide_false, Bool.false_or,
        beq_self_eq_true, Bool.false_eq_true, reduceIte]
      cases isReal
      · simp only [Bool.false_eq_true, reduceIte]
        simpa only [] using qDbdhiCore_challenge_random P A n d hBq hdeg hx hr0 α res.1.2
      · simp only [reduceIte, PMF.bind_const]
        simpa only [] using congrArg (fun w => ProbComp.eval (A.guess n (w, res.1.2)))
          (qDbdhiCore_challenge_real P n d hdeg s hα0)
  · simp [hxNe]

private lemma qDbdhiCore_guard_eq (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (n : ℕ) (d : P.G₀.Desc) (hdeg : B n ≤ degree n) {xGuess : ℕ} (hx : xGuess < B n)
    (s : ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    let α := s + (xGuess : ZMod q)
    let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
    dyVrfSimBad P B ⟨n, d, powers₀, α • P.G₁.generator d, 0⟩ xGuess =
      decide (∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0) := by
  intro q α powers₀
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hflen : (shiftedLinearPoly q (B n) xGuess none).length ≤ degree n + 1 :=
    (length_shiftedLinearPoly_le q (B n) xGuess none).trans (Nat.succ_le_succ hdeg)
  dsimp only [dyVrfSimBad]
  rw [P.G₀.evalPowers_ofFn (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d)
    α (P.G₀.generator d) (degree n + 1) _ hflen, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, (P.G₀.encode_injective d).eq_iff,
    (P.G₁.encode_injective d).eq_iff, smul_eq_zero, P.G₀.generator_ne_zero d,
    P.G₁.generator_ne_zero d, or_false, decide_eq_true_eq]
  exact shiftedLinearPoly_bad_iff hx s

private lemma qDbdhiCore_bind_beta_swap (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (hdeg : B n ≤ degree n) {xGuess : ℕ} (hx : xGuess < B n)
    (s : ZMod (P.G₀.order d)) (r : ℕ)
    (hnobad : ¬ ∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0) :
    let q := P.G₀.order d
    let α := s + (xGuess : ZMod q)
    let fα := Polynomial.evalCoeffList α ((shiftedLinearPoly q (B n) xGuess none).map Nat.cast)
    let δ : ZMod q := (r : ZMod q) * fα
    let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
    let powersWords := powers₀.map (P.G₀.encode d)
    let inWord := encProd P.G₀.encDesc (encProd encBits encBits)
      (d, (P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d)))
    (PMF.uniformOfFintype (ZMod q)).bind (fun β =>
      qDbdhiCore P degree B A n d isReal xGuess r α β) =
      (ProbComp.eval ((ProbOracleComp.runState (A.choose n inWord)
        (dyVrfSimOracle P B n d xGuess r powersWords)).run false)).bind fun res =>
        if res.2 || !(res.1.1 < B n) || !(res.1.1 == xGuess) then PMF.pure false
        else (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          let z := if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d
          ProbComp.eval (A.guess n
            (dyVrfSimChallengeWord P B ⟨n, d, powers₀, α • P.G₁.generator d, z⟩ xGuess r,
              res.1.2)) := by
  intro q α fα δ powers₀ powersWords inWord
  have hflen : (shiftedLinearPoly q (B n) xGuess none).length ≤ degree n + 1 :=
    (length_shiftedLinearPoly_le q (B n) xGuess none).trans (Nat.succ_le_succ hdeg)
  have hg₀' : P.G₀.smul (d, r, P.G₀.evalPowers (P.G₀.elemLenBound d) d
      (shiftedLinearPoly q (B n) xGuess none) powersWords) =
      P.G₀.encode d (δ • P.G₀.generator d) := by
    rw [P.G₀.evalPowers_ofFn (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d)
      α (P.G₀.generator d) (degree n + 1) _ hflen, P.G₀.smul_encode, smul_smul]
  have hpk₁ : P.G₁.add (d, P.G₁.encode d (α • P.G₁.generator d),
      P.G₁.smul (d, (q - xGuess % q) % q, P.G₁.encode d (P.G₁.generator d))) =
      P.G₁.encode d (s • P.G₁.generator d) := by
    rw [P.G₁.smul_encode, P.G₁.add_encode, ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg,
      ← add_smul]
    simp [α]
  have hL : ∀ β, qDbdhiCore P degree B A n d isReal xGuess r α β =
      (ProbComp.eval ((ProbOracleComp.runState (A.choose n inWord)
        (dyVrfSimOracle P B n d xGuess r powersWords)).run false)).bind fun res =>
        if res.2 || !(res.1.1 < B n) || !(res.1.1 == xGuess) then PMF.pure false
        else
          let z := if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d
          ProbComp.eval (A.guess n
            (dyVrfSimChallengeWord P B ⟨n, d, powers₀, α • P.G₁.generator d, z⟩ xGuess r,
              res.1.2)) := by
    intro β
    dsimp only [qDbdhiCore, dyVrfSimRunWithR]
    have hbadEq : dyVrfSimBad P B
        ⟨n, d, powers₀, α • P.G₁.generator d,
          if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d⟩ xGuess = false := by
      simpa only [dyVrfSimBad] using
        (qDbdhiCore_guard_eq P n d hdeg hx s).trans (decide_eq_false hnobad)
    rw [hbadEq]
    simp only [Bool.false_eq_true, reduceIte, dyVrfSimInput, dyVrfSimAfterChoose,
      ProbComp.eval_bind]
    have hin : encProd P.G₀.encDesc (encProd encBits encBits)
        (d, (P.G₀.smul (d, r, P.G₀.evalPowers (P.G₀.elemLenBound d) d
          (shiftedLinearPoly q (B n) xGuess none) powersWords),
          P.G₁.add (d, P.G₁.encode d (α • P.G₁.generator d),
            P.G₁.smul (d, (q - xGuess % q) % q, P.G₁.encode d (P.G₁.generator d))))) = inWord := by
      dsimp only [q, α, fα, δ, powersWords] at hg₀' hpk₁
      rw [hg₀', hpk₁]
    rw [hin]
    congr 1; funext res
    by_cases hb : res.2 || !(res.1.1 < B n) || !(res.1.1 == xGuess)
    · simp only [hb, ↓reduceIte, ProbComp.eval_pure]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      dsimp only [powers₀]
  simp_rw [hL]
  rw [PMF.bind_comm]
  congr 1; funext res
  by_cases hb : res.2 || !(res.1.1 < B n) || !(res.1.1 == xGuess)
  · simp only [hb, ↓reduceIte, PMF.bind_const]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]

private lemma if_val_eq_zero_natCast_ne_zero {q : ℕ} [Fact q.Prime] (r₀ : ZMod q) :
    ((if r₀.val = 0 then 1 else r₀.val : ℕ) : ZMod q) ≠ 0 := by
  let r := if r₀.val = 0 then 1 else r₀.val
  have hrpos : 0 < r := by
    dsimp only [r]
    split_ifs <;> omega
  have hrlt : r < q := by
    dsimp only [r]
    split_ifs
    · exact Nat.Prime.one_lt Fact.out
    · exact ZMod.val_lt r₀
  intro hz
  rw [ZMod.natCast_eq_zero_iff] at hz
  exact hrpos.ne' (Nat.eq_zero_of_dvd_of_lt hz hrlt)

private lemma qDbdhiCore_eq_dyVrfCoreUnifAtGuess (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (hBq : B n ≤ P.G₀.order d) (hdeg : B n ≤ degree n) {xGuess : ℕ} (hx : xGuess < B n)
    (s r₀ : ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    let r := if r₀.val = 0 then 1 else r₀.val
    let α := s + (xGuess : ZMod q)
    let fα := Polynomial.evalCoeffList α ((shiftedLinearPoly q (B n) xGuess none).map Nat.cast)
    let δ : ZMod q := (r : ZMod q) * fα
    (PMF.uniformOfFintype (ZMod q)).bind (fun β =>
      qDbdhiCore P degree B A n d isReal xGuess r α β) =
      dyVrfCoreUnifAtGuess P B A n d isReal xGuess δ s := by
  intro q r α fα δ
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hrz : (r : ZMod q) ≠ 0 := if_val_eq_zero_natCast_ne_zero r₀
  by_cases hbad : ∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0
  · have hbody : ∀ β, qDbdhiCore P degree B A n d isReal xGuess r α β = PMF.pure false := by
      intro β
      dsimp only [qDbdhiCore, dyVrfSimRunWithR]
      have hbadEq : dyVrfSimBad P B
          ⟨n, d, List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d,
            α • P.G₁.generator d,
            if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d⟩ xGuess = true := by
        simpa only [dyVrfSimBad] using
          (qDbdhiCore_guard_eq P n d hdeg hx s).trans (decide_eq_true hbad)
      rw [hbadEq]
      simp
    simp_rw [hbody]
    rw [PMF.bind_const]
    dsimp only [dyVrfCoreUnifAtGuess, dyVrfCoreBody]
    simp only [decide_eq_true hbad, Bool.or_true, reduceIte]
  · have hnobad_α : α ≠ 0 := fun h => hbad ⟨xGuess, Finset.mem_range.mpr hx, h⟩
    have hnobad_f : fα ≠ 0 := fun h => hbad ((shiftedLinearPoly_bad_iff hx s).mp (Or.inl h))
    have hδ0 : δ ≠ 0 := mul_ne_zero hrz hnobad_f
    let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
    let powersWords := powers₀.map (P.G₀.encode d)
    let inWord := encProd P.G₀.encDesc (encProd encBits encBits)
      (d, (P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d)))
    rw [qDbdhiCore_bind_beta_swap P A n d isReal hdeg hx s r hbad]
    have hcondF : (!(B n ≤ P.G₀.order d) || decide (δ = 0) ||
        decide (∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0)) = false := by
      simp only [decide_eq_true (show B n ≤ P.G₀.order d from hBq), Bool.not_true,
        Bool.false_or, decide_eq_false hδ0,
        decide_eq_false (show ¬ ∃ j ∈ Finset.range (B n),
          s + (j : ZMod (P.G₀.order d)) = 0 from hbad)]
    dsimp only [dyVrfCoreUnifAtGuess, dyVrfCoreBody]
    rw [hcondF]
    simp only [Bool.false_eq_true, reduceIte]
    have hbisim := (runState_dyVrfOracle_bisim P B n d (δ.val, s.val)
      (P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d))
      xGuess r powersWords
      (fun xq hxq hne => dyVrfSimReply_eq_wordEval P n d hdeg hx hxq hne s hbad)
      (fun res => if res.2 || !(res.1.1 < B n) || !(res.1.1 == xGuess) then PMF.pure false
        else (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          let z := if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d
          ProbComp.eval (A.guess n
            (dyVrfSimChallengeWord P B ⟨n, d, powers₀, α • P.G₁.generator d, z⟩ xGuess r,
              res.1.2)))
      (fun a => by simp) (A.choose n inWord) [] false rfl).symm
    rw [hbisim]
    congr 1
    funext res
    dsimp only
    exact qDbdhiCore_postChoose_bisim_eq P A n d isReal hBq hdeg hx hrz s hnobad_α res

private lemma dyVrfCoreUnifAtGuess_eq_pure_false_of_bad (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (xGuess : ℕ)
    (δ s : ZMod (P.G₀.order d))
    (hbad : ∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0) :
    dyVrfCoreUnifAtGuess P B A n d isReal xGuess δ s = PMF.pure false := by
  dsimp only [dyVrfCoreUnifAtGuess, dyVrfCoreBody]
  rw [decide_eq_true hbad]
  simp only [Bool.or_true, reduceIte]

private lemma qDbdhiSlice_advantage_le (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (hBq : B n ≤ P.G₀.order d) (hdeg : B n ≤ degree n) {xGuess : ℕ} (hx : xGuess < B n) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun r₀ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
            qDbdhiCore P degree B A n d isReal xGuess
              (if r₀.val = 0 then 1 else r₀.val) α β)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          dyVrfCoreUnifAtGuess P B A n d isReal xGuess δ s) ≤
      (P.G₀.order d : ℝ≥0)⁻¹ := by
  let q := P.G₀.order d
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hshift :
      ((PMF.uniformOfFintype (ZMod q)).bind fun r₀ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)).bind fun β =>
            qDbdhiCore P degree B A n d isReal xGuess
              (if r₀.val = 0 then 1 else r₀.val) α β) =
      (PMF.uniformOfFintype (ZMod q)).bind fun s =>
        (PMF.uniformOfFintype (ZMod q)).bind fun r₀ =>
          dyVrfCoreUnifAtGuess P B A n d isReal xGuess
            ((if r₀ = 0 then (1 : ZMod q) else r₀) *
              Polynomial.evalCoeffList (s + (xGuess : ZMod q))
                ((shiftedLinearPoly q (B n) xGuess none).map Nat.cast)) s := by
    rw [PMF.bind_comm]
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addRight (xGuess : ZMod q))]
    congr 1; funext s
    congr 1; funext r₀
    rw [show (Equiv.addRight (xGuess : ZMod q)) s = s + (xGuess : ZMod q) from rfl]
    rw [qDbdhiCore_eq_dyVrfCoreUnifAtGuess P A n d isReal hBq hdeg hx s r₀,
      natCast_ite_val_eq_ite]
  have hswapR :
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          dyVrfCoreUnifAtGuess P B A n d isReal xGuess δ s) =
      (PMF.uniformOfFintype (ZMod q)).bind fun s =>
        (PMF.uniformOfFintype (ZMod q)).bind fun δ =>
          dyVrfCoreUnifAtGuess P B A n d isReal xGuess δ s :=
    PMF.bind_comm _ _ _
  rw [hshift, hswapR]
  refine Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod q)) _ _ fun s => ?_
  by_cases hbad : ∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0
  · have hzero (f : ZMod q → ZMod q) :
        ((PMF.uniformOfFintype (ZMod q)).bind fun t =>
          dyVrfCoreUnifAtGuess P B A n d isReal xGuess (f t) s) = PMF.pure false := by
      simp_rw [dyVrfCoreUnifAtGuess_eq_pure_false_of_bad P B A n d isReal xGuess _ s hbad]
      exact PMF.bind_const _ _
    rw [hzero, hzero, Game.advantage_self]
    exact zero_le
  · have hfα : Polynomial.evalCoeffList (s + (xGuess : ZMod q))
        ((shiftedLinearPoly q (B n) xGuess none).map Nat.cast) ≠ 0 :=
      fun h => hbad ((shiftedLinearPoly_bad_iff hx s).mp (Or.inl h))
    exact uniform_zmod_nonzero_mul_advantage_le hfα
      (fun δ => dyVrfCoreUnifAtGuess P B A n d isReal xGuess δ s)

private noncomputable def qDbdhiAtDesc (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) : Game :=
  let q := P.G₀.order d
  (PMF.uniformOfFintype (ZMod q)).bind fun α =>
    (PMF.uniformOfFintype (ZMod q)).bind fun β =>
      if !(0 < B n && B n ≤ q) then PMF.pure false
      else
        (ProbComp.eval (ProbComp.sampleDyadicIndex (B n - 1))).bind fun xGuess =>
          if !(xGuess < B n) then PMF.pure false
          else
            (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
              let r := if rRaw = 0 then 1 else rRaw
              qDbdhiCore P degree B A n d isReal xGuess r α β

private noncomputable def qDbdhiAtDescUnifR (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) : Game :=
  let q := P.G₀.order d
  if !(0 < B n && B n ≤ q) then PMF.pure false
  else
    (ProbComp.eval (ProbComp.sampleDyadicIndex (B n - 1))).bind fun xGuess =>
      if !(xGuess < B n) then PMF.pure false
      else
        (PMF.uniformOfFintype (ZMod q)).bind fun r₀ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun α =>
            (PMF.uniformOfFintype (ZMod q)).bind fun β =>
              qDbdhiCore P degree B A n d isReal xGuess
                (if r₀.val = 0 then 1 else r₀.val) α β

private lemma qDbdhiAtDesc_commL (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
        (ProbComp.eval (ProbComp.sampleDyadicIndex (B n - 1))).bind fun xGuess =>
          if !(xGuess < B n) then PMF.pure false
          else (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
            qDbdhiCore P degree B A n d isReal xGuess (if rRaw = 0 then 1 else rRaw) α β) =
    (ProbComp.eval (ProbComp.sampleDyadicIndex (B n - 1))).bind fun xGuess =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          if !(xGuess < B n) then PMF.pure false
          else (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
            qDbdhiCore P degree B A n d isReal xGuess (if rRaw = 0 then 1 else rRaw) α β := by
  have h1 :
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (ProbComp.eval (ProbComp.sampleDyadicIndex (B n - 1))).bind fun xGuess =>
            if !(xGuess < B n) then PMF.pure false
            else (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
              qDbdhiCore P degree B A n d isReal xGuess (if rRaw = 0 then 1 else rRaw) α β) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (ProbComp.eval (ProbComp.sampleDyadicIndex (B n - 1))).bind fun xGuess =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
            if !(xGuess < B n) then PMF.pure false
            else (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
              qDbdhiCore P degree B A n d isReal xGuess (if rRaw = 0 then 1 else rRaw) α β := by
    congr 1; funext α; exact PMF.bind_comm _ _ _
  rw [h1]; exact PMF.bind_comm _ _ _

private lemma qDbdhiAtDesc_sampleExp_slice (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (xGuess : ℕ) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
            qDbdhiCore P degree B A n d isReal xGuess (if rRaw = 0 then 1 else rRaw) α β)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun r₀ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
            qDbdhiCore P degree B A n d isReal xGuess
              (if r₀.val = 0 then 1 else r₀.val) α β) ≤ 1 / 2 ^ n := by
  let q := P.G₀.order d
  rw [uniform_zmod_bind_comm3]
  refine Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod q)) _ _ fun α => ?_
  refine Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod q)) _ _ fun β => ?_
  have heqL :
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
        qDbdhiCore P degree B A n d isReal xGuess (if rRaw = 0 then 1 else rRaw) α β) =
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
        qDbdhiCore P degree B A n d isReal xGuess
          (if (rRaw : ZMod q).val = 0 then 1 else (rRaw : ZMod q).val) α β := by
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rRaw hr => ?_
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (P.G₀.lt_order_of_mem_support_sampleExp hr)]
  rw [heqL]
  exact P.G₀.advantage_bind_sampleExp_le n d fun r₀ =>
    qDbdhiCore P degree B A n d isReal xGuess (if r₀.val = 0 then 1 else r₀.val) α β

private lemma qDbdhiAtDesc_sampleExp_advantage_le (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) :
    Game.advantage (qDbdhiAtDesc P degree B A n d isReal)
      (qDbdhiAtDescUnifR P degree B A n d isReal) ≤ 1 / 2 ^ n := by
  let q := P.G₀.order d
  dsimp only [qDbdhiAtDesc, qDbdhiAtDescUnifR]
  by_cases hcond : 0 < B n ∧ B n ≤ q
  · have hc' : (0 < B n && B n ≤ P.G₀.order d) = true := Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hcond.1, decide_eq_true hcond.2⟩
    simp only [hc', Bool.not_true, Bool.false_eq_true, reduceIte]
    rw [qDbdhiAtDesc_commL]
    refine Game.advantage_bind_le_nnreal (ProbComp.eval (ProbComp.sampleDyadicIndex (B n - 1)))
      _ _ fun xGuess => ?_
    by_cases hx : xGuess < B n
    · simp only [hx, decide_true, Bool.not_true, Bool.false_eq_true, reduceIte]
      exact qDbdhiAtDesc_sampleExp_slice P degree B A n d isReal xGuess
    · simp [hx, PMF.bind_const]
  · have hcf : (0 < B n && B n ≤ P.G₀.order d) = false := by
      rw [Bool.and_eq_false_iff]; simpa [decide_eq_false_iff_not] using not_and_or.mp hcond
    simp [hcf, PMF.bind_const]

private noncomputable def dyVrfGuessDesc (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) : Game :=
  let q := P.G₀.order d
  if !(0 < B n && B n ≤ q) then PMF.pure false
  else
    (ProbComp.eval (ProbComp.sampleDyadicIndex (B n - 1))).bind fun xGuess =>
      if !(xGuess < B n) then PMF.pure false
      else
        (PMF.uniformOfFintype (ZMod q)).bind fun δ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun s =>
            dyVrfCoreUnifAtGuess P B A n d isReal xGuess δ s

private lemma dyVrfGuessDesc_qDbdhiAtDesc_advantage_le (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (hdeg : B n ≤ degree n) :
    Game.advantage (dyVrfGuessDesc P B A n d isReal) (qDbdhiAtDesc P degree B A n d isReal) ≤
      1 / 2 ^ n + (P.G₀.order d : ℝ≥0)⁻¹ := by
  let q := P.G₀.order d
  refine (Game.advantage_triangle _ (qDbdhiAtDescUnifR P degree B A n d isReal) _).trans ?_
  have h1 :
      Game.advantage (dyVrfGuessDesc P B A n d isReal)
        (qDbdhiAtDescUnifR P degree B A n d isReal) ≤ (q : ℝ≥0)⁻¹ := by
    dsimp only [dyVrfGuessDesc, qDbdhiAtDescUnifR]
    by_cases hcond : 0 < B n ∧ B n ≤ q
    · have hc' : (0 < B n && B n ≤ P.G₀.order d) = true := Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true hcond.1, decide_eq_true hcond.2⟩
      simp only [hc', Bool.not_true, Bool.false_eq_true, reduceIte]
      refine Game.advantage_bind_le_nnreal (ProbComp.eval (ProbComp.sampleDyadicIndex (B n - 1)))
        _ _ fun xGuess => ?_
      by_cases hx : xGuess < B n
      · simp only [hx, decide_true, Bool.not_true, Bool.false_eq_true, reduceIte]
        rw [Game.advantage_comm]
        exact qDbdhiSlice_advantage_le P A n d isReal hcond.2 hdeg hx
      · simp [hx]
    · have hcf : (0 < B n && B n ≤ P.G₀.order d) = false := by
        rw [Bool.and_eq_false_iff]; simpa [decide_eq_false_iff_not] using not_and_or.mp hcond
      simp [hcf]
  have h2 := (Game.advantage_comm _ _).trans_le
    (qDbdhiAtDesc_sampleExp_advantage_le P degree B A n d isReal)
  exact (add_le_add h1 h2).trans_eq (add_comm _ _)

private noncomputable def dyVrfCoreUnifDesc (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
      dyVrfCoreUnif P B A n d isReal δ s

private lemma dyVrfGuess_sum_fin_eq (B M : ℕ) [NeZero M] (hBM : B ≤ M)
    (μ : PMF ((ℕ × List Bool) × List ℕ))
    (tail : (ℕ × List Bool) × List ℕ → Game) :
    ((PMF.uniformOfFintype (Fin M)).bind fun i =>
      if !(i.val < B) then PMF.pure false
      else μ.bind fun res =>
        if !(res.1.1 < B) || decide (res.1.1 ∈ res.2) || !(res.1.1 == i.val) then
          PMF.pure false
        else tail res) true =
      (M : ℝ≥0∞)⁻¹ *
        (μ.bind fun res =>
          if !(res.1.1 < B) || decide (res.1.1 ∈ res.2) then PMF.pure false
          else tail res) true := by
  have hpull0 :
      ((PMF.uniformOfFintype (Fin M)).bind fun i =>
        if !(i.val < B) then PMF.pure false
        else μ.bind fun res =>
          if !(res.1.1 < B) || decide (res.1.1 ∈ res.2) || !(res.1.1 == i.val) then
            PMF.pure false
          else tail res) =
      (PMF.uniformOfFintype (Fin M)).bind fun i =>
        μ.bind fun res =>
          if !(i.val < B) then PMF.pure false
          else if !(res.1.1 < B) || decide (res.1.1 ∈ res.2) || !(res.1.1 == i.val) then
            PMF.pure false
          else tail res := by
    congr 1; funext i
    by_cases hi : i.val < B <;> simp [hi, PMF.bind_const]
  rw [hpull0, PMF.bind_comm, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun res => ?_
  rw [mul_left_comm]
  congr 1
  by_cases hbad : !(res.1.1 < B) || decide (res.1.1 ∈ res.2)
  · simp only [hbad, Bool.true_or, ↓reduceIte, PMF.bind_apply, tsum_fintype,
      PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.pure_apply, Bool.true_eq_false,
      ite_self, mul_zero, Finset.sum_const_zero]
  · have hlt : res.1.1 < B := by by_contra h; simp [h] at hbad
    let i₀ : Fin M := ⟨res.1.1, lt_of_lt_of_le hlt hBM⟩
    simp only [hbad, Bool.false_eq_true, ↓reduceIte, PMF.bind_apply, tsum_fintype,
      PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [Finset.sum_eq_single i₀]
    · simp [i₀, hlt]
    · intro i _ hne
      have hval : res.1.1 ≠ i.val := fun h => hne (Fin.ext h.symm)
      simp [beq_eq_false_iff_ne.mpr hval]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem

private lemma dyVrfCoreUnifDesc_eq_pure_false (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (hcond : ¬ (0 < B n ∧ B n ≤ P.G₀.order d)) :
    dyVrfCoreUnifDesc P B A n d isReal = PMF.pure false := by
  let q := P.G₀.order d
  dsimp only [dyVrfCoreUnifDesc]
  conv_rhs => rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod q)) (PMF.pure false)]
  congr 1; funext δ
  conv_rhs => rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod q)) (PMF.pure false)]
  congr 1; funext s
  rcases Nat.eq_zero_or_pos (B n) with h0 | hpos
  · dsimp only [dyVrfCoreUnif, dyVrfCoreBody]
    cases hguard : !(B n ≤ P.G₀.order d) || decide (δ = 0) ||
        decide (∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0)
    · simp only [Bool.false_eq_true, reduceIte]
      trans ((ProbComp.eval ((ProbOracleComp.runState
          (A.choose n (encProd P.G₀.encDesc (encProd encBits encBits) (d,
            (P.G₀.encode d (δ • P.G₀.generator d),
             P.G₁.encode d (s • P.G₁.generator d)))))
          (dyVrfOracle P B n d (δ.val, s.val)
            (P.G₀.encode d (δ • P.G₀.generator d),
             P.G₁.encode d (s • P.G₁.generator d)))).run [])).bind fun _ => PMF.pure false)
      · congr 1; funext res; simp [h0]
      · exact PMF.bind_const _ _
    · rfl
  · have hnot : ¬ (B n ≤ P.G₀.order d) := fun h => hcond ⟨hpos, h⟩
    simp [dyVrfCoreUnif, dyVrfCoreBody, hnot]

private lemma dyVrfGuessDesc_swap (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) :
    ((PMF.uniformOfFintype (Fin (dyadicSize (B n - 1)))).bind fun i =>
      if !(i.val < B n) then PMF.pure false
      else (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          dyVrfCoreUnifAtGuess P B A n d isReal i.val δ s) =
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
        (PMF.uniformOfFintype (Fin (dyadicSize (B n - 1)))).bind fun i =>
          if !(i.val < B n) then PMF.pure false
          else dyVrfCoreUnifAtGuess P B A n d isReal i.val δ s := by
  have hpull0 :
      ((PMF.uniformOfFintype (Fin (dyadicSize (B n - 1)))).bind fun i =>
        if !(i.val < B n) then PMF.pure false
        else (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
            dyVrfCoreUnifAtGuess P B A n d isReal i.val δ s) =
      (PMF.uniformOfFintype (Fin (dyadicSize (B n - 1)))).bind fun i =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
            if !(i.val < B n) then PMF.pure false
            else dyVrfCoreUnifAtGuess P B A n d isReal i.val δ s := by
    congr 1; funext i
    by_cases hi : i.val < B n
    · simp [hi]
    · simp only [hi, decide_false, Bool.not_false, reduceIte]
      exact ((PMF.bind_const _ _).trans (PMF.bind_const _ _)).symm
  rw [hpull0, PMF.bind_comm]
  congr 1; funext δ
  exact PMF.bind_comm _ _ _

private lemma dyVrfGuessDesc_apply_true_eq (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) :
    dyVrfGuessDesc P B A n d isReal true =
      (dyadicSize (B n - 1) : ℝ≥0∞)⁻¹ * dyVrfCoreUnifDesc P B A n d isReal true := by
  let q := P.G₀.order d
  by_cases hcond : 0 < B n ∧ B n ≤ q
  · have hc' : (0 < B n && B n ≤ P.G₀.order d) = true := Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hcond.1, decide_eq_true hcond.2⟩
    have hBM : B n ≤ dyadicSize (B n - 1) := by have hlt := lt_dyadicSize (B n - 1); omega
    dsimp only [dyVrfGuessDesc, dyVrfCoreUnifDesc]
    simp only [hc', Bool.not_true, Bool.false_eq_true, reduceIte,
      ProbComp.eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def]
    rw [dyVrfGuessDesc_swap, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun δ => ?_
    rw [mul_left_comm]
    congr 1
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun s => ?_
    rw [mul_left_comm]
    congr 1
    by_cases houter :
        !(B n ≤ q) || decide (δ = 0) || decide (∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0)
    · have houter' : (!(B n ≤ P.G₀.order d) || decide (δ = 0) ||
          decide (∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0)) = true := houter
      have hL :
          ((PMF.uniformOfFintype (Fin (dyadicSize (B n - 1)))).bind fun i =>
            if !(i.val < B n) then PMF.pure false
            else dyVrfCoreUnifAtGuess P B A n d isReal i.val δ s) = PMF.pure false := by
        conv_rhs =>
          rw [← PMF.bind_const (PMF.uniformOfFintype (Fin (dyadicSize (B n - 1)))) (PMF.pure false)]
        congr 1; funext i
        dsimp only [dyVrfCoreUnifAtGuess, dyVrfCoreBody]
        by_cases hi : i.val < B n
        · simp only [hi, decide_true, Bool.not_true, Bool.false_eq_true, reduceIte]
          rw [houter']; simp only [reduceIte]
        · simp only [hi, decide_false, Bool.not_false, reduceIte]
      rw [hL]
      dsimp only [dyVrfCoreUnif, dyVrfCoreBody]
      rw [houter']; simp
    · have houter' : (!(B n ≤ P.G₀.order d) || decide (δ = 0) ||
          decide (∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0)) = false := by
        simpa [q] using houter
      dsimp only [dyVrfCoreUnifAtGuess, dyVrfCoreUnif, dyVrfCoreBody]
      simp only [houter', Bool.false_eq_true, reduceIte, Bool.or_false]
      exact dyVrfGuess_sum_fin_eq (B n) (dyadicSize (B n - 1)) hBM _ _
  · have hcf : (0 < B n && B n ≤ P.G₀.order d) = false := by
      rw [Bool.and_eq_false_iff]; simpa [decide_eq_false_iff_not] using not_and_or.mp hcond
    rw [dyVrfCoreUnifDesc_eq_pure_false P B A n d isReal hcond]
    dsimp only [dyVrfGuessDesc]
    simp [hcf]

private lemma qDbdhiRealGame_eq_bind_qDbdhiAtDesc (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary) (n : ℕ) :
    P.qDbdhiRealGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n =
      (setup n).bind fun d => qDbdhiAtDesc P degree B A n d true := by
  dsimp only [qDbdhiRealGame, dyVrfToQDBDHIDistinguisher, qDbdhiAtDesc, qDbdhiCore,
    dyVrfSimWithGuess]
  congr 1; funext d; congr 1; funext α
  refine (PMF.bind_const (PMF.uniformOfFintype (ZMod (P.G₀.order d))) _).symm.trans ?_
  congr 1; funext β
  simp only [apply_ite ProbComp.eval, ProbComp.eval_bind, ProbComp.eval_pure, reduceIte]

private lemma qDbdhiRandomGame_eq_bind_qDbdhiAtDesc (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary) (n : ℕ) :
    P.qDbdhiRandomGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n =
      (setup n).bind fun d => qDbdhiAtDesc P degree B A n d false := by
  dsimp only [qDbdhiRandomGame, dyVrfToQDBDHIDistinguisher, qDbdhiAtDesc, qDbdhiCore,
    dyVrfSimWithGuess]
  congr 1; funext d; congr 1; funext α; congr 1; funext β
  simp only [apply_ite ProbComp.eval, ProbComp.eval_bind, ProbComp.eval_pure, Bool.false_eq_true,
    reduceIte]

private lemma dyVrfCoreUnif_advantage_le_scaled (P : PairingGroupFamily) (B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary) (n : ℕ) :
    Game.advantage
      ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d true)
      ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d false) =
    (dyadicSize (B n - 1) : ℝ≥0) *
      Game.advantage
        ((setup n).bind fun d => dyVrfGuessDesc P B A n d true)
        ((setup n).bind fun d => dyVrfGuessDesc P B A n d false) := by
  let M : ℕ := dyadicSize (B n - 1)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (dyadicSize_pos (B n - 1))
  have hrel (isReal : Bool) :
      ((setup n).bind fun d => dyVrfGuessDesc P B A n d isReal) true =
        (M : ℝ≥0∞)⁻¹ * ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d isReal) true := by
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun d => ?_
    rw [dyVrfGuessDesc_apply_true_eq, ← mul_assoc, mul_comm (setup n d) _, mul_assoc]
  have hreal (isReal : Bool) :
      (Game.succProbability ((setup n).bind fun d => dyVrfGuessDesc P B A n d isReal) : ℝ) =
        (M : ℝ)⁻¹ *
          (Game.succProbability ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d isReal) :
            ℝ) := by
    simp only [Game.coe_succProbability, hrel isReal, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_natCast, Game.coe_advantage, Game.coe_advantage,
    hreal true, hreal false, ← mul_sub, abs_mul, abs_inv, abs_of_pos hMpos, ← mul_assoc,
    mul_inv_cancel₀ hMpos.ne', one_mul]

private lemma dyVrfGame_eq_pure_false_of_zero (P : PairingGroupFamily) (B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary) (n : ℕ) (hB0 : B n = 0) (isReal : Bool) :
    (if isReal then dyVrfRealGame P B setup A n else dyVrfIdealGame P B setup A n) =
      PMF.pure false := by
  cases isReal <;>
    simp only [Bool.false_eq_true, reduceIte, dyVrfRealGame, dyVrfIdealGame] <;>
    · trans ((setup n).bind fun _ => PMF.pure false)
      · congr 1; funext d
        trans ((ProbComp.eval (dyWordKeyGen P n d)).bind fun _ => PMF.pure false)
        · congr 1; funext kp
          rcases kp with ⟨sk, pkWord⟩
          let inWord := encProd P.G₀.encDesc (encProd encBits encBits) (d, pkWord)
          trans ((ProbComp.eval ((ProbOracleComp.runState (A.choose n inWord)
              (dyVrfOracle P B n d sk pkWord)).run [])).bind fun _ => PMF.pure false)
          · congr 1; funext res; simp [hB0]
          · exact PMF.bind_const _ _
        · exact PMF.bind_const _ _
      · exact PMF.bind_const _ _

private lemma dyVrfInner_coreUnif_per_desc (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (hpos : 0 < B n) (isReal : Bool) :
    Game.advantage
      ((ProbComp.eval (dyWordKeyGen P n d)).bind fun kp =>
        let inWord := encProd P.G₀.encDesc (encProd encBits encBits) (d, kp.2)
        (ProbComp.eval ((ProbOracleComp.runState (A.choose n inWord)
          (dyVrfOracle P B n d kp.1 kp.2)).run [])).bind fun res =>
          if !(res.1.1 < B n) || decide (res.1.1 ∈ res.2) then PMF.pure false
          else match dyWordEvalWithProof P d kp.1 kp.2 res.1.1 with
            | none => PMF.pure false
            | some (yStarWord, _) =>
              if isReal then ProbComp.eval (A.guess n (yStarWord, res.1.2))
              else (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
                ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d), res.1.2)))
      (dyVrfCoreUnifDesc P B A n d isReal) ≤
      2 / 2 ^ n + 2 * (B n : ℝ≥0) * (P.G₀.order d : ℝ≥0)⁻¹ := by
  let mid : Game := (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ₀ =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
      dyVrfCoreGame P B A n d isReal δ₀ s
  refine (Game.advantage_triangle _ mid _).trans ?_
  have h1 := dyVrfInner_core_advantage_le P B A n d isReal
  have h2 := dyVrfCore_unif_advantage_le P B A n d isReal hpos
  calc _ ≤ (2 / 2 ^ n + (B n : ℝ≥0) / P.G₀.order d) + (B n : ℝ≥0) / P.G₀.order d :=
        add_le_add h1 h2
    _ = 2 / 2 ^ n + 2 * (B n : ℝ≥0) * (P.G₀.order d : ℝ≥0)⁻¹ := by
        rw [div_eq_mul_inv]; ring

private lemma advantage_bind_le_add_mul_expected_inv_order (P : PairingGroupFamily)
    (setup : PMF P.G₀.Desc) (f g : P.G₀.Desc → Game) (a b : ℝ≥0)
    (h : ∀ d, Game.advantage (f d) (g d) ≤ a + b * (P.G₀.order d : ℝ≥0)⁻¹) :
    Game.advantage (setup.bind f) (setup.bind g) ≤
      a + b * (∑' d, setup d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
  set E := ∑' d, setup d * (P.G₀.order d : ℝ≥0∞)⁻¹ with hE
  have hinv_le (d : P.G₀.Desc) : setup d * (P.G₀.order d : ℝ≥0∞)⁻¹ ≤ setup d := by
    have hq1 : (1 : ℝ≥0∞) ≤ P.G₀.order d := by
      exact_mod_cast (P.G₀.prime_order d).one_lt.le
    calc setup d * (P.G₀.order d : ℝ≥0∞)⁻¹ ≤ setup d * 1 := by
          gcongr
          exact ENNReal.inv_le_one.mpr hq1
      _ = setup d := mul_one _
  have hE_top : E ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((tsum_le_tsum hinv_le).trans_eq setup.tsum_coe)
  have hstep : (Game.advantage (setup.bind f) (setup.bind g) : ℝ≥0∞) ≤
      (a : ℝ≥0∞) + (b : ℝ≥0∞) * E := by
    calc (Game.advantage (setup.bind f) (setup.bind g) : ℝ≥0∞)
        ≤ ∑' d, setup d * (Game.advantage (f d) (g d) : ℝ≥0∞) :=
          Game.coe_advantage_bind_le_tsum setup f g
      _ ≤ ∑' d, setup d * ((a : ℝ≥0∞) + (b : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹) := by
          refine tsum_le_tsum fun d => mul_le_mul_of_nonneg_left ?_ zero_le
          have hd := ENNReal.coe_le_coe.mpr (h d)
          have hne0 : (P.G₀.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero
          simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_inv hne0,
            ENNReal.coe_natCast] using hd
      _ = ∑' d, (setup d * (a : ℝ≥0∞) + setup d * ((b : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹)) := by
          refine tsum_congr fun d => mul_add _ _ _
      _ = (a : ℝ≥0∞) + (b : ℝ≥0∞) * E := by
          rw [tsum_add, ENNReal.tsum_mul_right, setup.tsum_coe, one_mul, hE]
          congr 1
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun d => by ring
  have hto := ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr
      ⟨ENNReal.coe_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top hE_top⟩)
    hstep
  simpa only [ENNReal.toNNReal_coe, ENNReal.toNNReal_add ENNReal.coe_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hE_top),
    ENNReal.toNNReal_mul] using hto

private lemma dyVrfIdealGame_eq_realForm (P : PairingGroupFamily) (B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary) (n : ℕ) :
    dyVrfIdealGame P B setup A n =
      (setup n).bind fun d =>
        (ProbComp.eval (dyWordKeyGen P n d)).bind fun kp =>
          let inWord := encProd P.G₀.encDesc (encProd encBits encBits) (d, kp.2)
          (ProbComp.eval ((ProbOracleComp.runState (A.choose n inWord)
            (dyVrfOracle P B n d kp.1 kp.2)).run [])).bind fun res =>
            if !(res.1.1 < B n) || decide (res.1.1 ∈ res.2) then PMF.pure false
            else match dyWordEvalWithProof P d kp.1 kp.2 res.1.1 with
              | none => PMF.pure false
              | some (yStarWord, _) =>
                if false then ProbComp.eval (A.guess n (yStarWord, res.1.2))
                else (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
                  ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d), res.1.2)) := by
  dsimp only [dyVrfIdealGame]
  congr 1; funext d; congr 1; funext kp; congr 1; funext res
  by_cases hres : !(res.1.1 < B n) || decide (res.1.1 ∈ res.2)
  · simp [hres]
  · simp only [hres, Bool.false_eq_true, reduceIte]
    cases dyWordEvalWithProof P d kp.1 kp.2 res.1.1 <;> rfl

private lemma dyVrfGame_coreUnif_advantage_le (P : PairingGroupFamily) (B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary) (n : ℕ) (hpos : 0 < B n) (isReal : Bool) :
    Game.advantage
      (if isReal then dyVrfRealGame P B setup A n else dyVrfIdealGame P B setup A n)
      ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d isReal) ≤
      2 / 2 ^ n +
        2 * (B n : ℝ≥0) * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
  cases isReal
  · simp only [Bool.false_eq_true, reduceIte]
    rw [dyVrfIdealGame_eq_realForm]
    exact advantage_bind_le_add_mul_expected_inv_order P (setup n) _ _
      (2 / 2 ^ n) (2 * B n) fun d => dyVrfInner_coreUnif_per_desc P B A n d hpos false
  · simp only [reduceIte]
    exact advantage_bind_le_add_mul_expected_inv_order P (setup n) _ _
      (2 / 2 ^ n) (2 * B n) fun d => dyVrfInner_coreUnif_per_desc P B A n d hpos true

private lemma dyVrfGuess_advantage_le (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary) (n : ℕ)
    (hdeg : B n ≤ degree n) :
    Game.advantage
      ((setup n).bind fun d => dyVrfGuessDesc P B A n d true)
      ((setup n).bind fun d => dyVrfGuessDesc P B A n d false) ≤
      2 / 2 ^ n + 2 * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal +
        Game.advantage
          (P.qDbdhiRealGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)
          (P.qDbdhiRandomGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n) := by
  have hG : ∀ isReal,
      Game.advantage
        ((setup n).bind fun d => dyVrfGuessDesc P B A n d isReal)
        ((setup n).bind fun d => qDbdhiAtDesc P degree B A n d isReal) ≤
        1 / 2 ^ n + 1 * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := fun isReal =>
    advantage_bind_le_add_mul_expected_inv_order P (setup n) _ _ (1 / 2 ^ n) 1 fun d => by
      simpa only [one_mul] using
        dyVrfGuessDesc_qDbdhiAtDesc_advantage_le P degree B A n d isReal hdeg
  rw [qDbdhiRealGame_eq_bind_qDbdhiAtDesc, qDbdhiRandomGame_eq_bind_qDbdhiAtDesc]
  refine (Game.advantage_triangle _
    ((setup n).bind fun d => qDbdhiAtDesc P degree B A n d true) _).trans ?_
  refine (add_le_add (hG true) ((Game.advantage_triangle _
    ((setup n).bind fun d => qDbdhiAtDesc P degree B A n d false) _).trans
    (add_le_add le_rfl ((Game.advantage_comm _ _).trans_le (hG false))))).trans ?_
  refine le_of_eq ?_
  ring

/-- Explicit single-parameter security bound reducing the distinguishing advantage between
`dyVrfRealGame` and `dyVrfIdealGame` (no post-challenge oracle queries) to the `q`-DBDHI
distinguishing advantage of `dyVrfToQDBDHIDistinguisher P B A` plus statistical and expected
inverse group-order error terms. -/
theorem dyVrf_advantage_le (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary) (n : ℕ)
    (hdeg : B n ≤ degree n) :
    let invOrd := (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal
    Game.advantage (dyVrfRealGame P B setup A n) (dyVrfIdealGame P B setup A n) ≤
      4 / 2 ^ n + 4 * (B n : ℝ≥0) * invOrd +
        (dyadicSize (B n - 1) : ℝ≥0) *
          (2 / 2 ^ n + 2 * invOrd +
            Game.advantage
              (P.qDbdhiRealGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)
              (P.qDbdhiRandomGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)) := by
  intro invOrd
  by_cases hB0 : B n = 0
  · have hR : dyVrfRealGame P B setup A n = PMF.pure false := by
      simpa using dyVrfGame_eq_pure_false_of_zero P B setup A n hB0 true
    have hI : dyVrfIdealGame P B setup A n = PMF.pure false := by
      simpa using dyVrfGame_eq_pure_false_of_zero P B setup A n hB0 false
    rw [hR, hI, Game.advantage_self]
    exact zero_le
  · have hpos : 0 < B n := Nat.pos_of_ne_zero hB0
    have hRle :
        Game.advantage (dyVrfRealGame P B setup A n)
          ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d true) ≤
          2 / 2 ^ n + 2 * (B n : ℝ≥0) * invOrd := by
      simpa using dyVrfGame_coreUnif_advantage_le P B setup A n hpos true
    have hIle :
        Game.advantage ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d false)
          (dyVrfIdealGame P B setup A n) ≤ 2 / 2 ^ n + 2 * (B n : ℝ≥0) * invOrd := by
      rw [Game.advantage_comm]
      simpa using dyVrfGame_coreUnif_advantage_le P B setup A n hpos false
    have hH := dyVrfGuess_advantage_le P setup A n hdeg
    calc Game.advantage (dyVrfRealGame P B setup A n) (dyVrfIdealGame P B setup A n)
        ≤ Game.advantage (dyVrfRealGame P B setup A n)
            ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d true) +
          (Game.advantage
            ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d true)
            ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d false) +
          Game.advantage
            ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d false)
            (dyVrfIdealGame P B setup A n)) :=
          (Game.advantage_triangle _ _ _).trans
            (add_le_add le_rfl (Game.advantage_triangle _ _ _))
      _ ≤ (2 / 2 ^ n + 2 * (B n : ℝ≥0) * invOrd) +
          ((dyadicSize (B n - 1) : ℝ≥0) *
            (2 / 2 ^ n + 2 * invOrd +
              Game.advantage
                (P.qDbdhiRealGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)
                (P.qDbdhiRandomGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)) +
            (2 / 2 ^ n + 2 * (B n : ℝ≥0) * invOrd)) := by
          refine add_le_add hRle (add_le_add ?_ hIle)
          rw [dyVrfCoreUnif_advantage_le_scaled]
          exact mul_le_mul_of_nonneg_left hH zero_le
      _ = _ := by ring

end Cslib.Crypto.DodisYampolskiyVRF

namespace Cslib.Crypto.PairingGroupFamily

open Cslib.Crypto.DodisYampolskiyVRF
open Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-- Original pseudorandomness bound for a randomized-base word-level Dodis–Yampolskiy VRF on
`{0, ..., B n - 1}` with **no post-challenge oracle queries**, assuming `PairingGroupFamily.QDBDHI`
when `B` is computable in polynomial time in unary and `B n ≤ degree n` eventually (expected
inverse group order negligibility is derived directly from `QDBDHI`).

This is an original formalization inspired by Dodis and Yampolskiy (PKC 2005, Definition 1,
Definition 5, Section 4.2, and Theorem 2), with three material deviations:
1. **No post-challenge oracle queries:** `VRFAdversary.guess` receives `(yStarWord, stateWord)`
   only, with no evaluation oracle (unlike Definition 1(3) and Theorem 2's Guess stage).
2. **Randomized base in `pk`:** `dyWordKeyGen` puts a fresh random nonzero base `δ • g₀` in `pk.1`
   (`sk = (δ, s)`) instead of a fixed global generator `g₀`, with `dyWordVerify` rejecting `pk.1 =
   encode d 0`.
3. **Asymmetric / zero-inclusive `QDBDHI`:** `PairingGroupFamily.QDBDHI` exposes `α • g₁` in `G₁`,
   draws `α` from `ZMod q` (using `0⁻¹ = 0`) rather than `(ZMod q)ˣ`, and takes arbitrary `setup`.
-/
theorem QDBDHI.dyVrfPreChallengeSecure (P : PairingGroupFamily)
    {B degree : ℕ → ℕ} {setup : ℕ → PMF P.G₀.Desc}
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hdeg : ∀ᶠ n in Filter.atTop, B n ≤ degree n)
    (hQDBDHI : P.QDBDHI degree setup) :
    Game.Indistinguishable (dyVrfRealGame P B setup) (dyVrfIdealGame P B setup)
      VRFAdversary.IsPPT := by
  obtain ⟨c, k, hBk⟩ := hB.polyBounded_length.exists_le
  have hB_le (n : ℕ) : B n ≤ c * (n + 1) ^ k := by
    simpa [encUnary_apply, List.length_replicate] using hBk n
  have hdyadic : PolynomiallyBounded fun n => dyadicSize (B n - 1) := by
    refine PolynomiallyBounded.of_forall_le (2 * (c + 1)) k fun n => ?_
    have hBn := hB_le n
    have hdy := dyadicSize_le (B n - 1)
    have hsub : B n - 1 + 1 ≤ B n + 1 := by omega
    have hpow : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k _ (Nat.succ_pos n)
    nlinarith
  have hinv : Negligible fun n => (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal :=
    hQDBDHI.negligible_expected_inv_order
  intro A hA
  let advQ : ℕ → ℝ≥0 := fun n =>
    Game.advantage
      (P.qDbdhiRealGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)
      (P.qDbdhiRandomGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)
  have hadvQ : Negligible advQ := hQDBDHI _ (dyVrfToQDBDHIDistinguisher_isPPT P hB hA)
  have h2pow : Negligible fun n => (1 : ℝ≥0) / 2 ^ n := negligible_one_div_two_pow
  have hneg : Negligible fun n =>
      4 / 2 ^ n +
        4 * (B n : ℝ≥0) * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal +
        (dyadicSize (B n - 1) : ℝ≥0) * (2 / 2 ^ n +
          2 * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal + advQ n) := by
    have h4 : Negligible fun n => (4 : ℝ≥0) / 2 ^ n := by
      simpa [div_eq_mul_inv] using h2pow.const_mul 4
    have h2 : Negligible fun n => (2 : ℝ≥0) / 2 ^ n := by
      simpa [div_eq_mul_inv] using h2pow.const_mul 2
    have hBinv : Negligible fun n =>
        4 * (B n : ℝ≥0) * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
      have h4B : PolynomiallyBounded fun n => 4 * B n :=
        PolynomiallyBounded.of_forall_le (4 * c) k fun n => by
          have := hB_le n; nlinarith
      simpa [mul_assoc, Nat.cast_mul] using hinv.polynomiallyBounded_mul h4B
    have hinner : Negligible fun n =>
        2 / 2 ^ n + 2 * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal + advQ n :=
      (h2.add (hinv.const_mul 2)).add hadvQ
    exact (h4.add hBinv).add (hinner.polynomiallyBounded_mul hdyadic)
  refine negligible_of_eventually_le hneg ?_
  filter_upwards [hdeg] with n hdegn
  exact dyVrf_advantage_le P setup A n hdegn

end Cslib.Crypto.PairingGroupFamily
