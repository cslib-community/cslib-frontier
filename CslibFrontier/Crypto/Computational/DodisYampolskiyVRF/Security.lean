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
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.ModPoly
import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.ShiftedPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Randomized-Base Word-Level VRF and Pseudorandomness without Post-Challenge Queries

This module formalizes an **original** randomized-base word-level Verifiable Random Function
(`dyWordKeyGen`, `dyWordEvalWithProof`, `dyWordVerify`) over an asymmetric `PairingGroupFamily`,
certifies its polynomial-time / strict-PPT complexity over structured key and output records
(`WordSecretKey`, `WordPublicKey`, `WordKeyPair`, `WordEvalOutput`), proves completeness and
unconditional word-level uniqueness via `Cslib.Crypto.DodisYampolskiyVRF`, and reduces adaptive
pseudorandomness on `{0, ..., B n - 1}` **with no post-challenge oracle queries** to
`PairingGroupFamily.QDBDHI`.

This development is inspired by [DodisYampolskiy2005] (Definition 1, Definition 5, Construction
in Section 4.2, and Theorem 2, pp. 416–431), and differs materially in three respects (so
`PairingGroupFamily.QDBDHI.dyVrfPreChallengeSecure` is presented as an original result, not as a
theorem of that paper):

1. **No post-challenge oracle queries:** `VRFAdversary.guess` receives only `yStarWord` and
   `stateWord` and has no access to a post-challenge evaluation oracle (unlike
   [DodisYampolskiy2005], Definition 1(3) and Theorem 2's Guess stage).
2. **Randomized base in `pk`:** `dyWordKeyGen` generates a fresh random nonzero base `δ • g₀` in
   `pk.baseWord` (`sk = ⟨δ, s⟩`), whereas [DodisYampolskiy2005] fixes a single generator `g` in the
   public parameters (`PK = g^s`, `SK = s`). Verification `dyWordVerify` accordingly checks
   `pk.baseWord ≠ encode d 0` so uniqueness holds unconditionally for every decodable `(g₀', pk₁)`.
3. **Asymmetric / zero-inclusive novel `QDBDHI`:** `PairingGroupFamily.QDBDHI` exposes `α • g₁` in
   `G₁`, draws `α` uniformly from `ZMod q` (with `0⁻¹ = 0`) rather than `(ZMod q)ˣ`, and permits
   arbitrary `setup`.

## Main definitions

- `Cslib.Crypto.DodisYampolskiyVRF.dyParams`
- `Cslib.Crypto.DodisYampolskiyVRF.WordSecretKey`,
  `Cslib.Crypto.DodisYampolskiyVRF.encWordSecretKey`
- `Cslib.Crypto.DodisYampolskiyVRF.WordPublicKey`,
  `Cslib.Crypto.DodisYampolskiyVRF.encWordPublicKey`
- `Cslib.Crypto.DodisYampolskiyVRF.WordKeyPair`,
  `Cslib.Crypto.DodisYampolskiyVRF.encWordKeyPair`
- `Cslib.Crypto.DodisYampolskiyVRF.WordEvalOutput`,
  `Cslib.Crypto.DodisYampolskiyVRF.encWordEvalOutput`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordKeyGen`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordEvalWithProof`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordVerify`
- `Cslib.Crypto.DodisYampolskiyVRF.WordChooseInput`,
  `Cslib.Crypto.DodisYampolskiyVRF.encWordChooseInput`
- `Cslib.Crypto.DodisYampolskiyVRF.WordChoice`,
  `Cslib.Crypto.DodisYampolskiyVRF.encWordChoice`
- `Cslib.Crypto.DodisYampolskiyVRF.WordGuessInput`,
  `Cslib.Crypto.DodisYampolskiyVRF.encWordGuessInput`
- `Cslib.Crypto.DodisYampolskiyVRF.VRFAdversary`
- `Cslib.Crypto.DodisYampolskiyVRF.VRFAdversary.IsPPT`
- `Cslib.Crypto.DodisYampolskiyVRF.dyVrfOracle`
- `Cslib.Crypto.DodisYampolskiyVRF.dyVrfRealExperiment`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyVrfIdealExperiment`
- `Cslib.Crypto.DodisYampolskiyVRF.dyVrfRealGame`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyVrfIdealGame`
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
    (dyParams P d g₀').target ≠ 0 :=
  fun h => hg₀' <| P.pair_right_generator_injective d <| by
    simpa only [dyParams, Params.target, map_zero, LinearMap.zero_apply] using h

/-- Left non-degeneracy of `dyParams P d g₀'` with respect to `P.G₁.generator d`. -/
theorem dyParams_leftNondegenerate (P : PairingGroupFamily) (d : P.G₀.Desc)
    (g₀' : P.G₀.Carrier d) :
    (dyParams P d g₀').LeftNondegenerate :=
  fun _ ha => P.pair_right_generator_injective d <| by
    simpa only [dyParams, map_zero, LinearMap.zero_apply] using ha

/-- Word-level secret key `(baseExp, secretExp)` for the randomized-base Dodis–Yampolskiy VRF:
`baseExp` is the nonzero base scalar `δ ∈ {1, ..., q - 1}` and `secretExp` is the secret VRF
exponent `s ∈ {0, ..., q - 1}`. -/
@[ext] structure WordSecretKey where
  /-- Nonzero scalar `δ` defining the randomized public base `δ • g₀`. -/
  baseExp : ℕ
  /-- Secret VRF exponent `s` defining `s • g₁`. -/
  secretExp : ℕ
deriving DecidableEq

/-- Binary encoding of `WordSecretKey`: `baseExp` framed in binary (`encNat`), followed by
`secretExp` in binary (`encNat`). -/
enc_structure encWordSecretKey : WordSecretKey where
  baseExp : encNat,
  secretExp : encNat

/-- Word-level public key `(baseWord, pkWord)` for the randomized-base Dodis–Yampolskiy VRF:
`baseWord` encodes the randomized base `g₀' = δ • g₀ ∈ G₀` and `pkWord` encodes
`pk₁ = s • g₁ ∈ G₁`. -/
@[ext] structure WordPublicKey where
  /-- Encoded randomized base element `g₀' ∈ G₀`. -/
  baseWord : List Bool
  /-- Encoded public key element `pk₁ = s • g₁ ∈ G₁`. -/
  pkWord : List Bool
deriving DecidableEq

/-- Binary encoding of `WordPublicKey`: `baseWord` framed, followed by `pkWord` unframed. -/
enc_structure encWordPublicKey : WordPublicKey where
  baseWord : encBits,
  pkWord : encBits

/-- Word-level VRF key pair `(sk, pk)` returned by `dyWordKeyGen`. -/
@[ext] structure WordKeyPair where
  /-- Word-level secret key `(baseExp, secretExp)`. -/
  sk : WordSecretKey
  /-- Word-level public key `(baseWord, pkWord)`. -/
  pk : WordPublicKey
deriving DecidableEq

/-- Binary encoding of `WordKeyPair`: `sk` framed via `encWordSecretKey`, followed by `pk` via
`encWordPublicKey`. -/
enc_structure encWordKeyPair : WordKeyPair where
  sk : encWordSecretKey,
  pk : encWordPublicKey

/-- Word-level VRF evaluation output `(valueWord, proofWord)` produced by
`dyWordEvalWithProof`. -/
@[ext] structure WordEvalOutput where
  /-- Encoded VRF output `y ∈ GT`. -/
  valueWord : List Bool
  /-- Encoded VRF proof `π ∈ G₀`. -/
  proofWord : List Bool
deriving DecidableEq

/-- Binary encoding of `WordEvalOutput`: `valueWord` framed, followed by `proofWord` unframed. -/
enc_structure encWordEvalOutput : WordEvalOutput where
  valueWord : encBits,
  proofWord : encBits

/-- Word-level key generation for the randomized-base Dodis–Yampolskiy VRF: samples
`δ ∈ {1, ..., q - 1}` and `s ∈ {0, ..., q - 1}` via `sampleExp`, outputting
`⟨⟨δ, s⟩, ⟨δ • g₀, s • g₁⟩⟩`. -/
@[expose] noncomputable def dyWordKeyGen (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp WordKeyPair := do
  let δRaw ← P.G₀.sampleExp n d
  let δ := if δRaw = 0 then 1 else δRaw
  let s ← P.G₀.sampleExp n d
  let baseWord := P.G₀.smul (d, δ, P.G₀.encode d (P.G₀.generator d))
  let pkWord := P.G₁.smul (d, s, P.G₁.encode d (P.G₁.generator d))
  return ⟨⟨δ, s⟩, ⟨baseWord, pkWord⟩⟩

/-- Word-level VRF evaluation with proof: returns `none` when `sk.secretExp + x ≡ 0 (mod q)` and
otherwise computes `(sk.secretExp + x)⁻¹ mod q` via Fermat's little theorem
`powMod q ((sk.secretExp + x) % q) (q - 2)` to output `some ⟨yWord, piWord⟩`. -/
@[expose] def dyWordEvalWithProof (P : PairingGroupFamily) (d : P.G₀.Desc) (sk : WordSecretKey)
    (pk : WordPublicKey) (x : ℕ) : Option WordEvalOutput :=
  let q := P.G₀.order d
  if (sk.secretExp + x) % q = 0 then
    none
  else
    let inv := powMod q ((sk.secretExp + x) % q) (q - 2)
    let piWord := P.G₀.smul (d, inv, pk.baseWord)
    let yWord := P.pairEncoded (d, piWord, P.G₁.encode d (P.G₁.generator d))
    some ⟨yWord, piWord⟩

/-- Word-level VRF verification checking that `pk.baseWord` is not the encoded group identity
(`pk.baseWord != P.G₀.encode d 0`), `pair π (pk₁ + x • g₁) = pair g₀' g₁`, and
`pair π g₁ = y`. -/
@[expose] def dyWordVerify (P : PairingGroupFamily) (d : P.G₀.Desc) (pk : WordPublicKey)
    (x : ℕ) (out : WordEvalOutput) : Bool :=
  let g₁Word := P.G₁.encode d (P.G₁.generator d)
  let pkPlusX := P.G₁.add (d, pk.pkWord, P.G₁.smul (d, x, g₁Word))
  let targetWord := P.pairEncoded (d, pk.baseWord, g₁Word)
  (pk.baseWord != P.G₀.encode d 0) &&
    (P.pairEncoded (d, out.proofWord, pkPlusX) == targetWord) &&
    (P.pairEncoded (d, out.proofWord, g₁Word) == out.valueWord)

/-- Word-level VRF key generation runs in strict probabilistic polynomial time. -/
@[fun_prop] theorem isPPTOn_dyWordKeyGen (P : PairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {d : α → P.G₀.Desc}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc P.G₀.encDesc) :
    IsPPTOn enc encWordKeyPair (fun a => dyWordKeyGen P (n a) (d a)) := by
  have _ := P.G₁.computableInPolyTime_smul
  have _ : IsPPTOn (encProd encUnary P.G₀.encDesc) encNat (fun p => P.G₀.sampleExp p.1 p.2) :=
    P.G₀.isPPTOn_sampleExp (by realize_ppt) (by realize_ppt)
  realize_ppt [dyWordKeyGen]

/-- Word-level VRF evaluation with proof runs in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_dyWordEvalWithProof (P : PairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool}
    {d : α → P.G₀.Desc} {sk : α → WordSecretKey} {pk : α → WordPublicKey} {x : α → ℕ}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hsk : ComputableInPolyTime sk enc encWordSecretKey)
    (hpk : ComputableInPolyTime pk enc encWordPublicKey)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => dyWordEvalWithProof P (d a) (sk a) (pk a) (x a))
      enc (encSilentOption encWordEvalOutput) := by
  have _ := P.computableInPolyTime_pairEncoded
  have _ := ComputableInPolyTime.binary_mod
  have _ : ComputableInPolyTime (fun ⟨q, a, e⟩ => powMod q a e)
      (encProd encNat (encProd encNat encNat)) encNat :=
    computableInPolyTime_powMod (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [dyWordEvalWithProof]

/-- Word-level VRF verification runs in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_dyWordVerify (P : PairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool}
    {d : α → P.G₀.Desc} {pk : α → WordPublicKey} {x : α → ℕ} {out : α → WordEvalOutput}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hpk : ComputableInPolyTime pk enc encWordPublicKey)
    (hx : ComputableInPolyTime x enc encNat)
    (hout : ComputableInPolyTime out enc encWordEvalOutput) :
    ComputableInPolyTime (fun a => dyWordVerify P (d a) (pk a) (x a) (out a))
      enc encBool := by
  have _ := P.G₁.computableInPolyTime_add
  have _ := P.G₁.computableInPolyTime_smul
  have _ := P.computableInPolyTime_pairEncoded
  realize_ppt [dyWordVerify, bne]

private lemma mod_eq_zero_iff_zmod_add_eq_zero {q : ℕ} (a b : ℕ) :
    (a + b) % q = 0 ↔ ((a : ZMod q) + (b : ZMod q)) = 0 := by
  rw [← Nat.cast_add, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]

/-- Exact equivalence between word-level `dyWordEvalWithProof` and algebraic
`Params.evalWithProof`. -/
theorem dyWordEvalWithProof_eq_evalWithProof (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sk : WordSecretKey) (g₀' : P.G₀.Carrier d) (pk₁Word : List Bool) (x : ℕ) :
    dyWordEvalWithProof P d sk ⟨P.G₀.encode d g₀', pk₁Word⟩ x =
      ((dyParams P d g₀').evalWithProof (sk.secretExp : ZMod (P.G₀.order d))
        (x : ZMod (P.G₀.order d))).map fun out =>
        ⟨P.GT.encode d out.value, P.G₀.encode d out.proof⟩ := by
  dsimp only [dyWordEvalWithProof, Params.evalWithProof]
  by_cases hadd : ((sk.secretExp : ZMod (P.G₀.order d)) + (x : ZMod (P.G₀.order d))) = 0
  · have hmod : (sk.secretExp + x) % P.G₀.order d = 0 :=
      (mod_eq_zero_iff_zmod_add_eq_zero (q := P.G₀.order d) sk.secretExp x).mpr hadd
    simp [hadd, hmod]
  · have hmod : (sk.secretExp + x) % P.G₀.order d ≠ 0 := fun h0 =>
      hadd ((mod_eq_zero_iff_zmod_add_eq_zero (q := P.G₀.order d) sk.secretExp x).mp h0)
    simp only [hmod, hadd, ↓reduceIte, Option.map_some, Option.some.injEq, WordEvalOutput.mk.injEq]
    have hinv :
        (powMod (P.G₀.order d) ((sk.secretExp + x) % P.G₀.order d) (P.G₀.order d - 2) :
          ZMod (P.G₀.order d)) =
          ((sk.secretExp : ZMod (P.G₀.order d)) + (x : ZMod (P.G₀.order d)))⁻¹ := by
      have hval : (((sk.secretExp : ZMod (P.G₀.order d)) + (x : ZMod (P.G₀.order d)))).val =
          (sk.secretExp + x) % P.G₀.order d := by
        rw [← Nat.cast_add, ZMod.val_natCast]
      rw [← hval]
      exact powMod_sub_two_zmod _ hadd
    have hpi : P.G₀.smul (d,
        powMod (P.G₀.order d) ((sk.secretExp + x) % P.G₀.order d) (P.G₀.order d - 2),
        P.G₀.encode d g₀') =
        P.G₀.encode d ((dyParams P d g₀').proof (sk.secretExp : ZMod (P.G₀.order d))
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
    dyWordVerify P d ⟨P.G₀.encode d g₀', P.G₁.encode d pk₁⟩ x
      ⟨P.GT.encode d y, P.G₀.encode d π⟩ = true ↔
      g₀' ≠ 0 ∧ (dyParams P d g₀').verify pk₁ (x : ZMod (P.G₀.order d)) y π := by
  dsimp only [dyWordVerify, dyParams, Params.verify, Params.target]
  rw [P.G₁.smul_encode, P.G₁.add_encode, P.pairEncoded_encode, P.pairEncoded_encode,
    P.pairEncoded_encode, Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne,
    (P.G₀.encode_injective d).ne_iff, beq_iff_eq, beq_iff_eq,
    (P.GT.encode_injective d).eq_iff, (P.GT.encode_injective d).eq_iff, and_assoc]

/-- Word-level completeness: any output of `dyWordEvalWithProof` under a nonzero base `g₀'` passes
`dyWordVerify`. -/
theorem dyWordVerify_dyWordEvalWithProof (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sk : WordSecretKey) (g₀' : P.G₀.Carrier d) (hg₀' : g₀' ≠ 0) (x : ℕ)
    {out : WordEvalOutput}
    (heval : dyWordEvalWithProof P d sk
      ⟨P.G₀.encode d g₀',
       P.G₁.encode d ((sk.secretExp : ZMod (P.G₀.order d)) • P.G₁.generator d)⟩ x =
      some out) :
    dyWordVerify P d
      ⟨P.G₀.encode d g₀',
       P.G₁.encode d ((sk.secretExp : ZMod (P.G₀.order d)) • P.G₁.generator d)⟩
      x out = true := by
  rw [dyWordEvalWithProof_eq_evalWithProof, Option.map_eq_some_iff] at heval
  obtain ⟨algOut, hout, rfl⟩ := heval
  obtain ⟨hadd, rfl⟩ := ((dyParams P d g₀').evalWithProof_eq_some_iff _ _ algOut).mp hout
  exact (dyWordVerify_iff_verify P d g₀' _ x _ _).mpr
    ⟨hg₀', (dyParams P d g₀').verify_eval_proof hadd⟩

/-- Unconditional word-level VRF uniqueness for every decodable public key `(g₀', pk₁)` and
decodable output/proof `(y, π)` across all inputs `x : ℕ` (including when `pk₁ + x • g₁ = 0` or
`g₀' = 0`). -/
theorem dyWordVerify_unique (P : PairingGroupFamily) (d : P.G₀.Desc)
    (g₀' : P.G₀.Carrier d) (pk₁ : P.G₁.Carrier d) (x : ℕ)
    {y₁ y₂ : P.GT.Carrier d} {π₁ π₂ : P.G₀.Carrier d}
    (hv₁ : dyWordVerify P d ⟨P.G₀.encode d g₀', P.G₁.encode d pk₁⟩ x
      ⟨P.GT.encode d y₁, P.G₀.encode d π₁⟩ = true)
    (hv₂ : dyWordVerify P d ⟨P.G₀.encode d g₀', P.G₁.encode d pk₁⟩ x
      ⟨P.GT.encode d y₂, P.G₀.encode d π₂⟩ = true) :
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

/-- Input record for the adaptive query stage `VRFAdversary.choose`. -/
structure WordChooseInput (P : PairingGroupFamily) where
  /-- The security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Public pairing-group descriptor. -/
  groupParameters : P.G₀.Desc
  /-- Word-level VRF public key `(baseWord, pkWord)`. -/
  pk : WordPublicKey

/-- Structured polynomial-time encoding of `WordChooseInput P`: unary `secParam`, framed
`groupParameters`, and `pk` via `encWordPublicKey`. -/
enc_structure encWordChooseInput (P : PairingGroupFamily) : WordChooseInput P where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  pk : encWordPublicKey

/-- Output record `(xStar, stateWord)` of the adaptive query stage `VRFAdversary.choose`. -/
@[ext] structure WordChoice where
  /-- Challenge input index selected by the adversary. -/
  xStar : ℕ
  /-- Saved state bits passed to `VRFAdversary.guess`. -/
  stateWord : List Bool
deriving DecidableEq

/-- Binary encoding of `WordChoice`: `xStar` framed in binary (`encNat`), followed by `stateWord`
unframed. -/
enc_structure encWordChoice : WordChoice where
  xStar : encNat,
  stateWord : encBits

/-- Input record for the distinguishing stage `VRFAdversary.guess`. -/
@[ext] structure WordGuessInput where
  /-- The security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Challenge target-group word (`out.valueWord` in the real experiment, `β • gT` in the ideal
  experiment). -/
  yStarWord : List Bool
  /-- Saved state bits returned by `VRFAdversary.choose`. -/
  stateWord : List Bool
deriving DecidableEq

/-- Binary encoding of `WordGuessInput`: unary `secParam`, framed `yStarWord`, and unframed
`stateWord`. -/
enc_structure encWordGuessInput : WordGuessInput where
  secParam : encUnary,
  yStarWord : encBits,
  stateWord : encBits

/-- An adaptive VRF distinguisher over `P` **without post-challenge oracle queries**: `choose`
receives `(n, d, pk)`, adaptively queries a VRF evaluation oracle on binary words, and outputs a
`WordChoice` (`xStar` and `stateWord`); `guess` receives `(n, yStarWord, stateWord)` and outputs a
decision bit. -/
structure VRFAdversary (P : PairingGroupFamily) where
  /-- Adaptive query phase outputting `⟨xStar, stateWord⟩`. -/
  choose : ℕ → P.G₀.Desc → WordPublicKey → WordOracleComp Unit WordChoice
  /-- Distinguishing phase given `yStarWord` and `stateWord` with no evaluation oracle. -/
  guess : ℕ → List Bool → List Bool → ProbComp Bool

/-- Uniform strict PPT admissibility for a `VRFAdversary P` over `encWordChooseInput P`,
`encWordChoice`, and `encWordGuessInput`. -/
structure VRFAdversary.IsPPT {P : PairingGroupFamily} (A : VRFAdversary P) : Prop where
  /-- Choice stage is uniform strict oracle PPT on `encWordChooseInput P`. -/
  choose : IsOraclePPTOn (encWordChooseInput P) encWordChoice
    (fun x => A.choose x.secParam x.groupParameters x.pk)
  /-- Distinguishing stage is uniform strict PPT on `encWordGuessInput`. -/
  guess : IsPPTOn encWordGuessInput encBool
    (fun x => A.guess x.secParam x.yStarWord x.stateWord)

/-- Stateful VRF evaluation oracle recording queried inputs `xq < B` and rejecting out-of-domain
or undefined queries with `[]`. -/
@[expose] def dyVrfOracle (P : PairingGroupFamily) (B : ℕ) (d : P.G₀.Desc)
    (sk : WordSecretKey) (pk : WordPublicKey) :
    Unit × List Bool → StateT (List ℕ) ProbComp (List Bool)
  | (_, reqBits), queried =>
    let xq := ofBits reqBits
    if xq < B then
      match dyWordEvalWithProof P d sk pk xq with
      | some out => pure (encWordEvalOutput out, xq :: queried)
      | none => pure ([], xq :: queried)
    else
      pure ([], queried)

/-- Fixed-group real adaptive VRF pseudorandomness experiment on `{0, ..., B - 1}` (no
post-challenge oracle queries): `yStarWord` is the genuine VRF evaluation `out.valueWord` at
`choice.xStar` whenever `choice.xStar < B`, `choice.xStar ∉ queried`, and `dyWordEvalWithProof` is
defined at `choice.xStar`. -/
@[expose] noncomputable def dyVrfRealExperiment (P : PairingGroupFamily) (B n : ℕ)
    (A : VRFAdversary P) (d : P.G₀.Desc) : Experiment := do
  let kp ← dyWordKeyGen P n d
  let (choice, queried) ← ((A.choose n d kp.pk).runState (dyVrfOracle P B d kp.sk kp.pk)).run []
  if !(choice.xStar < B) || decide (choice.xStar ∈ queried) then
    return false
  else
    match dyWordEvalWithProof P d kp.sk kp.pk choice.xStar with
    | none => return false
    | some out => A.guess n out.valueWord choice.stateWord

/-- Fixed-group ideal adaptive VRF pseudorandomness experiment on `{0, ..., B - 1}` (no
post-challenge oracle queries): the challenge passed to `A.guess` is a fresh uniform target-group
element `β • gT` whenever `choice.xStar < B`, `choice.xStar ∉ queried`, and `dyWordEvalWithProof`
is defined at `choice.xStar`. -/
@[expose] noncomputable def dyVrfIdealExperiment (P : PairingGroupFamily) (B n : ℕ)
    (A : VRFAdversary P) (d : P.G₀.Desc) : Experiment := do
  let kp ← dyWordKeyGen P n d
  let (choice, queried) ← ((A.choose n d kp.pk).runState (dyVrfOracle P B d kp.sk kp.pk)).run []
  if !(choice.xStar < B) || decide (choice.xStar ∈ queried) then
    return false
  else
    match dyWordEvalWithProof P d kp.sk kp.pk choice.xStar with
    | none => return false
    | some _ =>
      let β ← $ᵗ ZMod (P.G₀.order d)
      A.guess n (P.GT.encode d (β • P.GT.generator d)) choice.stateWord

/-- Real adaptive VRF pseudorandomness game on `{0, ..., B n - 1}` (no post-challenge oracle
queries), drawing group parameters from `setup n` and running `dyVrfRealExperiment`. -/
@[expose] noncomputable def dyVrfRealGame (P : PairingGroupFamily) (B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary P) (n : ℕ) : Game :=
  Game.withSetup (setup n) (dyVrfRealExperiment P (B n) n A)

/-- Ideal adaptive VRF pseudorandomness game on `{0, ..., B n - 1}` (no post-challenge oracle
queries), drawing group parameters from `setup n` and running `dyVrfIdealExperiment`. -/
@[expose] noncomputable def dyVrfIdealGame (P : PairingGroupFamily) (B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary P) (n : ℕ) : Game :=
  Game.withSetup (setup n) (dyVrfIdealExperiment P (B n) n A)

private noncomputable def dyVrfSimReply (P : PairingGroupFamily) (B : ℕ) (d : P.G₀.Desc)
    (xGuess r : ℕ) (powersWords : List (List Bool)) (xq : ℕ) : List Bool :=
  let q := P.G₀.order d
  let xqUnary := min B xq
  let qCoeffs := shiftedLinearPoly q B xGuess (some xqUnary)
  let piWord := P.G₀.smul (d, r, P.G₀.evalPowers (P.G₀.elemLenBound d) d qCoeffs powersWords)
  let yWord := P.pairEncoded (d, piWord, P.G₁.encode d (P.G₁.generator d))
  encWordEvalOutput ⟨yWord, piWord⟩

private noncomputable def dyVrfSimOracle (P : PairingGroupFamily) (B : ℕ) (d : P.G₀.Desc)
    (xGuess r : ℕ) (powersWords : List (List Bool)) :
    Unit × List Bool → StateT Bool ProbComp (List Bool)
  | (_, reqBits), aborted =>
    let xq := ofBits reqBits
    if xq < B then
      if xq == xGuess then
        pure ([], true)
      else
        pure (dyVrfSimReply P B d xGuess r powersWords xq, aborted)
    else
      pure ([], aborted)

private noncomputable def dyVrfSimBad (P : PairingGroupFamily) (B : ℕ → ℕ) (x : QDBDHIInput P)
    (xGuess : ℕ) : Bool :=
  let d := x.groupParameters
  let powersWords := x.powers₀.map (P.G₀.encode d)
  let fCoeffs := shiftedLinearPoly (P.G₀.order d) (B x.secParam) xGuess none
  P.G₀.evalPowers (P.G₀.elemLenBound d) d fCoeffs powersWords == P.G₀.encode d 0 ||
    P.G₁.encode d x.leftOne == P.G₁.encode d 0

private noncomputable def dyVrfSimPublicKey (P : PairingGroupFamily) (B : ℕ → ℕ)
    (x : QDBDHIInput P) (xGuess r : ℕ) : WordPublicKey :=
  let d := x.groupParameters
  let q := P.G₀.order d
  let powersWords := x.powers₀.map (P.G₀.encode d)
  let fCoeffs := shiftedLinearPoly q (B x.secParam) xGuess none
  let g₀Raw := P.G₀.evalPowers (P.G₀.elemLenBound d) d fCoeffs powersWords
  let g₁Word := P.G₁.encode d (P.G₁.generator d)
  let baseWord := P.G₀.smul (d, r, g₀Raw)
  let pkWord := P.G₁.add (d, P.G₁.encode d x.leftOne,
    P.G₁.smul (d, (q - xGuess % q) % q, g₁Word))
  ⟨baseWord, pkWord⟩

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
    (A : VRFAdversary P) (x : QDBDHIInput P) (xGuess r : ℕ) (res : WordChoice × Bool) :
    ProbComp Bool :=
  let (choice, aborted) := res
  if aborted || !(choice.xStar < B x.secParam) || !(choice.xStar == xGuess) then
    return false
  else
    A.guess x.secParam (dyVrfSimChallengeWord P B x xGuess r) choice.stateWord

private noncomputable def dyVrfSimRunWithR (P : PairingGroupFamily) (B : ℕ → ℕ) (A : VRFAdversary P)
    (x : QDBDHIInput P) (xGuess r : ℕ) : ProbComp Bool :=
  if dyVrfSimBad P B x xGuess then
    return false
  else do
    let d := x.groupParameters
    let powersWords := x.powers₀.map (P.G₀.encode d)
    let res ← ((A.choose x.secParam d (dyVrfSimPublicKey P B x xGuess r)).runState
      (dyVrfSimOracle P (B x.secParam) d xGuess r powersWords)).run false
    dyVrfSimAfterChoose P B A x xGuess r res

private noncomputable def dyVrfSimWithGuess (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (x : QDBDHIInput P) (xGuess : ℕ) : ProbComp Bool := do
  let rRaw ← P.G₀.sampleExp x.secParam x.groupParameters
  let r := if rRaw = 0 then 1 else rRaw
  dyVrfSimRunWithR P B A x xGuess r

/-- Uniform strict PPT `q`-DBDHI distinguisher constructed from an adaptive VRF adversary `A`. -/
noncomputable def dyVrfToQDBDHIDistinguisher (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) : P.QDBDHIDistinguisher :=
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

private structure SimCaller (P : PairingGroupFamily) where
  input : QDBDHIInput P
  xGuess : ℕ
  r : ℕ

private enc_structure simCallerEnc (P : PairingGroupFamily) : SimCaller P where
  input : P.encQDBDHIInput,
  xGuess : encUnary,
  r : encNat

private lemma computableInPolyTime_simShiftedPoly (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun c : SimCaller P =>
        shiftedLinearPoly (P.G₀.order c.input.groupParameters) (B c.input.secParam) c.xGuess none)
      (simCallerEnc P) (encList encNat) :=
  computableInPolyTime_shiftedLinearPoly
    (fun c : SimCaller P => (P.G₀.prime_order c.input.groupParameters).pos)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)

private lemma computableInPolyTime_simEvalPowers (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : QDBDHIInput P × List ℕ =>
        P.G₀.evalPowers (P.G₀.elemLenBound p.1.groupParameters) p.1.groupParameters p.2
          (p.1.powers₀.map (P.G₀.encode p.1.groupParameters)))
      (encProd P.encQDBDHIInput (encList encNat)) encBits :=
  P.G₀.computableInPolyTime_evalPowers
    (P.G₀.computableInPolyTime_elemLenBound (by realize_ppt)) (by realize_ppt) (by realize_ppt)
    ((encQDBDHIInput_powers₀_bits P).comp (by realize_ppt))

private lemma computableInPolyTime_dyVrfSimReply (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun p : SimCaller P × List Bool =>
        dyVrfSimReply P (B p.1.input.secParam) p.1.input.groupParameters p.1.xGuess p.1.r
          (p.1.input.powers₀.map (P.G₀.encode p.1.input.groupParameters)) (ofBits p.2))
      (encProd (simCallerEnc P) encBits) encBits := by
  have _ := P.computableInPolyTime_pairEncoded
  have _ := computableInPolyTime_simEvalPowers P
  have _ : ComputableInPolyTime
      (fun p : SimCaller P × List Bool =>
        shiftedLinearPoly (P.G₀.order p.1.input.groupParameters) (B p.1.input.secParam)
          p.1.xGuess (some (min (B p.1.input.secParam) (ofBits p.2))))
      (encProd (simCallerEnc P) encBits) (encList encNat) :=
    computableInPolyTime_shiftedLinearPoly
      (fun p => (P.G₀.prime_order p.1.input.groupParameters).pos)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
      ((ComputableInPolyTime.optionSome encUnary).comp
        (.binary_min_unary' (by realize_ppt) (by realize_ppt)))
  realize_ppt [dyVrfSimReply]

private lemma computableInPolyTime_dyVrfPrep (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun c : SimCaller P =>
        WordChooseInput.mk c.input.secParam c.input.groupParameters
          (dyVrfSimPublicKey P B c.input c.xGuess c.r))
      (simCallerEnc P) (encWordChooseInput P) := by
  have _ := P.G₁.computableInPolyTime_add
  have _ := P.G₁.computableInPolyTime_smul
  have _ := ComputableInPolyTime.binary_mod
  have _ := computableInPolyTime_simShiftedPoly P hB
  have _ := computableInPolyTime_simEvalPowers P
  dsimp only [dyVrfSimPublicKey]
  realize_ppt

private lemma isPPTOn_dyVrfSimOracle (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    IsPPTOn (encHandlerCall (simCallerEnc P) (encFinEnum Unit) encBool)
      (encProd encBits encBool)
      (fun ⟨c, req, st⟩ =>
        dyVrfSimOracle P (B c.input.secParam) c.input.groupParameters c.xGuess c.r
          (c.input.powers₀.map (P.G₀.encode c.input.groupParameters)) req st) := by
  have _ := computableInPolyTime_dyVrfSimReply P hB
  have hdet : ComputableInPolyTime
      (fun (⟨c, ⟨_, reqBits⟩, aborted⟩ : SimCaller P × (Unit × List Bool) × Bool) =>
        let xq := ofBits reqBits
        if xq < B c.input.secParam then
          if xq == c.xGuess then ([], true)
          else
            (dyVrfSimReply P (B c.input.secParam) c.input.groupParameters c.xGuess c.r
              (c.input.powers₀.map (P.G₀.encode c.input.groupParameters)) xq, aborted)
        else ([], aborted))
      (encHandlerCall (simCallerEnc P) (encFinEnum Unit) encBool) (encProd encBits encBool) := by
    realize_ppt
  refine hdet.isPPTOn.congr ?_
  rintro ⟨c, ⟨_, req⟩, s⟩
  dsimp only [dyVrfSimOracle]
  split_ifs <;> rfl

private lemma isPPTOn_dyVrfSimRun (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary)
    {A : VRFAdversary P}
    (hA : IsOraclePPTOn (encWordChooseInput P) encWordChoice
      (fun x => A.choose x.secParam x.groupParameters x.pk)) :
    IsPPTOn (simCallerEnc P) (encProd encWordChoice encBool)
      (fun c : SimCaller P =>
        ((A.choose c.input.secParam c.input.groupParameters
            (dyVrfSimPublicKey P B c.input c.xGuess c.r)).runState
          (dyVrfSimOracle P (B c.input.secParam) c.input.groupParameters c.xGuess c.r
            (c.input.powers₀.map (P.G₀.encode c.input.groupParameters)))).run
          false) := by
  let replyFn : SimCaller P × List Bool → List Bool := fun p =>
    dyVrfSimReply P (B p.1.input.secParam) p.1.input.groupParameters p.1.xGuess p.1.r
      (p.1.input.powers₀.map (P.G₀.encode p.1.input.groupParameters)) (ofBits p.2)
  have _ := computableInPolyTime_dyVrfSimReply P hB
  have hresComp : ComputableInPolyTime
      (fun pair : SimCaller P × List Bool => (replyFn pair).length + 1)
      (encProd (simCallerEnc P) encBits) encUnary := by
    realize_ppt [replyFn]
  refine hA.isPPTOn_runState (operationEncoding := encFinEnum Unit)
    (oracle := fun c : SimCaller P =>
      dyVrfSimOracle P (B c.input.secParam) c.input.groupParameters c.xGuess c.r
        (c.input.powers₀.map (P.G₀.encode c.input.groupParameters)))
    (prepare := fun c : SimCaller P =>
      ⟨c.input.secParam, c.input.groupParameters, dyVrfSimPublicKey P B c.input c.xGuess c.r⟩)
    (initial := fun _ => false)
    (resources := fun c reqBits => (replyFn (c, reqBits)).length + 1)
    (computableInPolyTime_dyVrfPrep P hB) (isPPTOn_dyVrfSimOracle P hB)
    (by realize_ppt) (fun _ _ => True) (fun _ => trivial) hresComp ?_
  intro c req s _ res hres
  dsimp only [dyVrfSimOracle] at hres
  split_ifs at hres with hlt heq <;>
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres <;>
    subst hres <;>
    refine ⟨trivial, ?_, by simp [encBool]⟩ <;> simp [replyFn]

private lemma computableInPolyTime_dyVrfSimChallengeWord (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun c : SimCaller P => dyVrfSimChallengeWord P B c.input c.xGuess c.r)
      (simCallerEnc P) encBits := by
  have _ := P.computableInPolyTime_pairEncoded
  have _ := P.GT.computableInPolyTime_add
  have _ := P.GT.computableInPolyTime_smul
  have _ := ComputableInPolyTime.binary_mod
  have _ := computableInPolyTime_simShiftedPoly P hB
  have _ := computableInPolyTime_simEvalPowers P
  have _ := ComputableInPolyTime.listTail encNat
  have _ := ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0
  dsimp only [dyVrfSimChallengeWord]
  realize_ppt

private lemma isPPTOn_dyVrfAfterChoose (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary)
    {A : VRFAdversary P} (hA : A.IsPPT) :
    IsPPTOn (encProd (simCallerEnc P) (encProd encWordChoice encBool)) encBool
      (fun p => dyVrfSimAfterChoose P B A p.1.input p.1.xGuess p.1.r p.2) := by
  have _ := computableInPolyTime_dyVrfSimChallengeWord P hB
  dsimp only [dyVrfSimAfterChoose]
  exact IsPPTOn.cond (by realize_ppt) (by realize_ppt)
    (hA.guess.preprocess
      (prepare := fun (⟨c, choice, _⟩ : SimCaller P × WordChoice × Bool) =>
        ⟨c.input.secParam, dyVrfSimChallengeWord P B c.input c.xGuess c.r, choice.stateWord⟩)
      (by realize_ppt))

private lemma computableInPolyTime_dyVrfSimGuard (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun c : SimCaller P => dyVrfSimBad P B c.input c.xGuess)
      (simCallerEnc P) encBool := by
  have _ := computableInPolyTime_simShiftedPoly P hB
  have _ := computableInPolyTime_simEvalPowers P
  dsimp only [dyVrfSimBad]
  realize_ppt

private lemma isPPTOn_dyVrfRStep (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary)
    {A : VRFAdversary P} (hA : A.IsPPT) :
    IsPPTOn (encProd P.encQDBDHIInput encUnary) encBool
      (fun p : QDBDHIInput P × ℕ => dyVrfSimWithGuess P B A p.1 p.2) := by
  have hrunOnCaller : IsPPTOn (simCallerEnc P) encBool
      (fun c : SimCaller P => dyVrfSimRunWithR P B A c.input c.xGuess c.r) := by
    dsimp only [dyVrfSimRunWithR]
    exact IsPPTOn.cond (computableInPolyTime_dyVrfSimGuard P hB) (by realize_ppt)
      (IsPPTOn.bind_with (isPPTOn_dyVrfSimRun P hB hA.choose) (isPPTOn_dyVrfAfterChoose P hB hA))
  have _ : IsPPTOn (encProd (encProd P.encQDBDHIInput encUnary) encNat) encBool
      (fun (⟨⟨x, xGuess⟩, r⟩ : (QDBDHIInput P × ℕ) × ℕ) => dyVrfSimRunWithR P B A x xGuess r) :=
    (hrunOnCaller.preprocess
      (prepare := fun (⟨⟨x, xGuess⟩, r⟩ : (QDBDHIInput P × ℕ) × ℕ) => ⟨x, xGuess, r⟩)
      (by realize_ppt)).congr fun ⟨⟨_, _⟩, _⟩ => rfl
  have _ : IsPPTOn (encProd encUnary P.G₀.encDesc) encNat (fun p => P.G₀.sampleExp p.1 p.2) :=
    P.G₀.isPPTOn_sampleExp (by realize_ppt) (by realize_ppt)
  realize_ppt [dyVrfSimWithGuess]

/-- The `q`-DBDHI distinguisher `dyVrfToQDBDHIDistinguisher P B A` is uniform strict PPT whenever
`B` is computable in polynomial time in unary and `A` satisfies `VRFAdversary.IsPPT`. -/
theorem dyVrfToQDBDHIDistinguisher_isPPT (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) {A : VRFAdversary P} (hA : A.IsPPT) :
    (dyVrfToQDBDHIDistinguisher P B A).IsPPT := by
  have _ : IsPPTOn encUnary encUnary ProbComp.sampleDyadicIndex :=
    isPPTOn_sampleDyadicIndex (by realize_ppt)
  have _ := isPPTOn_dyVrfRStep P hB hA
  unfold QDBDHIDistinguisher.IsPPT dyVrfToQDBDHIDistinguisher
  refine IsPPTOn.cond (by realize_ppt) (by realize_ppt) ?_
  refine IsPPTOn.bind_with (by realize_ppt) ?_
  exact IsPPTOn.cond (by realize_ppt) (by realize_ppt) (by realize_ppt)

/-! ### Oracle simulation until abort and concrete advantage bound -/

private lemma runState_dyVrfOracle_bisim {α : Type} (P : PairingGroupFamily) (B : ℕ)
    (d : P.G₀.Desc) (sk : WordSecretKey) (pk : WordPublicKey)
    (xGuess r : ℕ) (powersWords : List (List Bool))
    (hreply : ∀ xq < B, xq ≠ xGuess →
      (match dyWordEvalWithProof P d sk pk xq with
      | some out => encWordEvalOutput out
      | none => []) = dyVrfSimReply P B d xGuess r powersWords xq)
    (f : α × Bool → Game) (hf : ∀ a, f (a, true) = PMF.pure false)
    (prog : WordOracleComp Unit α) :
    (ProbComp.eval ((prog.runState (dyVrfOracle P B d sk pk)).run [])).bind
      (fun res => f (res.1, decide (xGuess ∈ res.2))) =
    (ProbComp.eval
      ((prog.runState (dyVrfSimOracle P B d xGuess r powersWords)).run false)).bind f := by
  let oReal : Unit × List Bool → StateT (List ℕ) PMF (List Bool) :=
    fun q s => ProbComp.eval (dyVrfOracle P B d sk pk q s)
  let oSim : Unit × List Bool → StateT Bool PMF (List Bool) :=
    fun q s => ProbComp.eval (dyVrfSimOracle P B d xGuess r powersWords q s)
  let oFlag : Unit × List Bool → StateT Bool PMF (List Bool)
    | (_, reqBits), aborted =>
      let xq := ofBits reqBits
      if xq < B then
        let ans := match dyWordEvalWithProof P d sk pk xq with
          | some out => encWordEvalOutput out
          | none => []
        PMF.pure (ans, decide (xGuess = xq) || aborted)
      else
        PMF.pure ([], aborted)
  have hmap :
      (ProbOracleComp.runWith oReal prog []).map (fun (a, q) => (a, decide (xGuess ∈ q))) =
        ProbOracleComp.runWith oFlag prog false := by
    simpa only [List.not_mem_nil, decide_false] using
      ProbOracleComp.runWith_map_state oReal oFlag (fun q => decide (xGuess ∈ q))
        (fun ⟨_, reqBits⟩ queried => by
          dsimp only [oReal, oFlag, dyVrfOracle]
          split_ifs with hlt
          · cases dyWordEvalWithProof P d sk pk (ofBits reqBits) <;>
              simp [List.mem_cons, Bool.decide_or]
          · simp)
        prog []
  have hiub : ProbOracleComp.IdenticalUntilBad oFlag oSim (· = true) := by
    refine ProbOracleComp.identicalUntilBad_iff.mpr ⟨?_, ?_, ?_⟩
    · rintro ⟨_, reqBits⟩ s hs a s' hs'
      obtain rfl := Bool.eq_false_iff.mpr hs
      obtain rfl := Bool.eq_false_iff.mpr hs'
      dsimp only [oFlag, oSim, dyVrfSimOracle]
      by_cases hlt : ofBits reqBits < B
      · by_cases heq : ofBits reqBits = xGuess
        · rw [heq] at hlt ⊢
          simp [hlt]
        · have hne' : xGuess ≠ ofBits reqBits := Ne.symm heq
          have hr := hreply (ofBits reqBits) hlt heq
          simp only [hlt, ↓reduceIte, beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true,
            decide_eq_false hne', Bool.false_or, ProbComp.eval_pure, hr]
      · simp [hlt]
    · rintro ⟨_, reqBits⟩ s rfl x hx
      dsimp only [oFlag] at hx
      split_ifs at hx <;> simp_all
    · rintro ⟨_, reqBits⟩ s rfl x hx
      dsimp only [oSim, dyVrfSimOracle] at hx
      split_ifs at hx <;> simp_all
  rw [ProbOracleComp.eval_runState, ProbOracleComp.eval_runState]
  have hbind : (ProbOracleComp.runWith oReal prog []).bind
      (fun res => f (res.1, decide (xGuess ∈ res.2))) =
      (ProbOracleComp.runWith oFlag prog false).bind f := by
    rw [← hmap, PMF.bind_map]; rfl
  rw [hbind]
  apply Cslib.Probability.PMF.ext_bool
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun ⟨a, b⟩ => ?_
  cases b
  · rw [hiub.run_apply prog false a false Bool.false_ne_true]
  · simp [hf a]

private noncomputable def dyVrfCoreBody (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal useWordEval : Bool)
    (xGuess? : Option ℕ) (outerBad : Bool) (δ s : ZMod (P.G₀.order d)) : Game :=
  let q := P.G₀.order d
  if outerBad then
    PMF.pure false
  else
    let pk : WordPublicKey :=
      ⟨P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d)⟩
    (ProbComp.eval
      (((A.choose n d pk).runState (dyVrfOracle P (B n) d ⟨δ.val, s.val⟩ pk)).run [])).bind
      fun res =>
        let badRes := !(res.1.xStar < B n) || decide (res.1.xStar ∈ res.2) ||
          match xGuess? with
          | none => false
          | some xGuess => !(res.1.xStar == xGuess)
        if badRes then
          PMF.pure false
        else if useWordEval then
          match dyWordEvalWithProof P d ⟨δ.val, s.val⟩ pk res.1.xStar with
          | none => PMF.pure false
          | some out =>
            if isReal then ProbComp.eval (A.guess n out.valueWord res.1.stateWord)
            else (PMF.uniformOfFintype (ZMod q)).bind fun β =>
              ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d)) res.1.stateWord)
        else if isReal then
          let yStar := (dyParams P d (δ • P.G₀.generator d)).eval s (res.1.xStar : ZMod q)
          ProbComp.eval (A.guess n (P.GT.encode d yStar) res.1.stateWord)
        else
          (PMF.uniformOfFintype (ZMod q)).bind fun β =>
            ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d)) res.1.stateWord)

private noncomputable def dyVrfCoreGame (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (δ₀ s : ZMod (P.G₀.order d)) : Game :=
  dyVrfCoreBody P B A n d isReal false none
    (decide (∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0))
    (if δ₀ = 0 then 1 else δ₀) s

private noncomputable def dyVrfCoreMid (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (δ₀ s : ZMod (P.G₀.order d)) : Game :=
  dyVrfCoreBody P B A n d isReal true none false (if δ₀ = 0 then 1 else δ₀) s

private noncomputable def dyVrfExperimentAt (P : PairingGroupFamily) (B n : ℕ)
    (A : VRFAdversary P) (isReal : Bool) (d : P.G₀.Desc) : Experiment :=
  if isReal then dyVrfRealExperiment P B n A d else dyVrfIdealExperiment P B n A d

private lemma eval_dyVrfExperimentAt_eq_sampleExp_mid (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) :
    ProbComp.eval (dyVrfExperimentAt P (B n) n A isReal d) =
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δRaw =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun sRaw =>
          dyVrfCoreMid P B A n d isReal
            (δRaw : ZMod (P.G₀.order d)) (sRaw : ZMod (P.G₀.order d)) := by
  have ite_bind {α β : Type} (b : Bool) (p : PMF α) (f g : α → PMF β) :
      (if b then p.bind f else p.bind g) = p.bind fun a => if b then f a else g a := by
    cases b <;> rfl
  simp only [dyVrfExperimentAt, dyVrfRealExperiment, dyVrfIdealExperiment, dyWordKeyGen,
    apply_ite ProbComp.eval, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    ite_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun δRaw hδ =>
    Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun sRaw hs => ?_
  have hδlt := P.G₀.lt_order_of_mem_support_sampleExp hδ
  have hslt := P.G₀.lt_order_of_mem_support_sampleExp hs
  have hδz : ((if δRaw = 0 then 1 else δRaw : ℕ) : ZMod (P.G₀.order d)) =
      if (δRaw : ZMod (P.G₀.order d)) = 0 then 1 else (δRaw : ZMod (P.G₀.order d)) := by
    by_cases h0 : δRaw = 0
    · simp [h0]
    · have h0z : (δRaw : ZMod (P.G₀.order d)) ≠ 0 := fun hzero =>
        h0 (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hzero) hδlt)
      simp [h0, h0z]
  have hval1 :
      (if (δRaw : ZMod (P.G₀.order d)) = 0 then (1 : ZMod (P.G₀.order d))
       else (δRaw : ZMod (P.G₀.order d))).val =
      if δRaw = 0 then 1 else δRaw := by
    rw [← hδz, ZMod.val_natCast, Nat.mod_eq_of_lt]
    split_ifs
    · exact (P.G₀.prime_order d).one_lt
    · exact hδlt
  have hval2 : (sRaw : ZMod (P.G₀.order d)).val = sRaw := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hslt]
  dsimp only [dyVrfCoreMid, dyVrfCoreBody]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false,
    hval1, hval2, P.G₀.smul_encode, P.G₁.smul_encode, hδz]
  congr 1
  funext ⟨choice, queried⟩
  by_cases hbad : (!decide (choice.xStar < B n) || decide (choice.xStar ∈ queried)) = true
  · cases isReal <;> simp only [↓reduceIte, Bool.false_eq_true, hbad]
  · cases isReal
    · simp only [Bool.false_eq_true, ↓reduceIte, hbad]
      cases dyWordEvalWithProof P d _ _ choice.xStar
      · exact ProbComp.eval_pure false
      · simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
    · simp only [↓reduceIte, hbad]
      cases dyWordEvalWithProof P d _ _ choice.xStar
      · exact ProbComp.eval_pure false
      · rfl

private lemma dyVrfMid_core_advantage_le (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ₀ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          dyVrfCoreMid P B A n d isReal δ₀ s)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ₀ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          dyVrfCoreGame P B A n d isReal δ₀ s) ≤
      (B n : ℝ≥0) / P.G₀.order d := by
  let q := P.G₀.order d
  let bad : Finset (ZMod q) := (Finset.range (B n)).image fun j : ℕ => -(j : ZMod q)
  have hbad_card : bad.card ≤ B n := Finset.card_image_le.trans (by simp)
  peel_binds δ₀
  have hagree : ∀ s, s ∉ bad →
      dyVrfCoreMid P B A n d isReal δ₀ s = dyVrfCoreGame P B A n d isReal δ₀ s := by
    intro s hs
    have hnobad : ¬ ∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0 := by
      rintro ⟨j, hj, hzero⟩
      exact hs (Finset.mem_image.mpr ⟨j, hj, (eq_neg_of_add_eq_zero_left hzero).symm⟩)
    dsimp only [dyVrfCoreMid, dyVrfCoreGame, dyVrfCoreBody]
    simp only [hnobad, decide_false, Bool.false_eq_true, ↓reduceIte]
    congr 1; funext ⟨choice, queried⟩
    by_cases hres : !(choice.xStar < B n) || decide (choice.xStar ∈ queried)
    · simp [hres]
    · have hlt : choice.xStar < B n := by by_contra hnot; simp [hnot] at hres
      have hne : s + (choice.xStar : ZMod q) ≠ 0 :=
        fun h => hnobad ⟨choice.xStar, Finset.mem_range.mpr hlt, h⟩
      have hev := dyWordEvalWithProof_eq_evalWithProof P d
        ⟨(if δ₀ = 0 then (1 : ZMod q) else δ₀).val, s.val⟩
        ((if δ₀ = 0 then (1 : ZMod q) else δ₀) • P.G₀.generator d)
        (P.G₁.encode d (s • P.G₁.generator d)) choice.xStar
      rw [ZMod.natCast_zmod_val] at hev
      simp only [hres, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rw [hev]
      dsimp only [Params.evalWithProof]
      simp only [hne, ↓reduceIte, Option.map_some]
  refine (Game.advantage_bind_uniformOfFintype_of_notMem_le bad _ _ hagree).trans ?_
  rw [ZMod.card]
  exact NNReal.coe_le_coe.mp (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbad_card)
    (Nat.cast_nonneg _))

private lemma dyVrfInner_core_advantage_le (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) :
    Game.advantage
      (ProbComp.eval (dyVrfExperimentAt P (B n) n A isReal d))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ₀ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          dyVrfCoreGame P B A n d isReal δ₀ s) ≤
      2 / 2 ^ n + (B n : ℝ≥0) / P.G₀.order d := by
  rw [eval_dyVrfExperimentAt_eq_sampleExp_mid]
  game_trans
    [((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ₀ =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
        dyVrfCoreMid P B A n d isReal δ₀ s)]
    using [P.G₀.advantage_bind_sampleExp_pair_le n d (dyVrfCoreMid P B A n d isReal),
      dyVrfMid_core_advantage_le P B A n d isReal]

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
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt hbound), Nat.mod_eq_of_lt (lt_of_lt_of_le hx hbound)]
  exact hj

private noncomputable def dyVrfCoreUnif (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (δ s : ZMod (P.G₀.order d)) : Game :=
  let q := P.G₀.order d
  dyVrfCoreBody P B A n d isReal false none
    (!(B n ≤ q) || decide (δ = 0) || decide (∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0))
    δ s

private lemma dyVrfCore_unif_advantage_le (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (hpos : 0 < B n) :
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
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (xGuess : ℕ)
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

private lemma shiftedLinearPoly_bad_iff {q : ℕ} [Fact q.Prime] {bound xGuess : ℕ}
    (hx : xGuess < bound) (s : ZMod q) :
    (Polynomial.evalCoeffList (s + (xGuess : ZMod q))
        ((shiftedLinearPoly q bound xGuess none).map Nat.cast) = 0 ∨
      s + (xGuess : ZMod q) = 0) ↔
      ∃ j ∈ Finset.range bound, s + (j : ZMod q) = 0 := by
  rw [evalCoeffList_shiftedLinearPoly_none, Finset.prod_eq_zero_iff]
  constructor
  · rintro (⟨j, _, hzero⟩ | hzero)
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
    (hxq : xq < B n) (hne : xq ≠ xGuess) (s : ZMod (P.G₀.order d))
    (hnobad : ¬ ∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0) :
    let q := P.G₀.order d
    let α := s + (xGuess : ZMod q)
    let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
    let powersWords := powers₀.map (P.G₀.encode d)
    let fα := Polynomial.evalCoeffList α ((shiftedLinearPoly q (B n) xGuess none).map Nat.cast)
    let δ : ZMod q := (r : ZMod q) * fα
    (match dyWordEvalWithProof P d ⟨δ.val, s.val⟩
        ⟨P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d)⟩ xq with
    | some out => encWordEvalOutput out
    | none => []) = dyVrfSimReply P (B n) d xGuess r powersWords xq := by
  intro q α powers₀ powersWords fα δ
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hne0 : s + (xq : ZMod q) ≠ 0 :=
    fun h => hnobad ⟨xq, Finset.mem_range.mpr hxq, h⟩
  have hev := dyWordEvalWithProof_eq_evalWithProof P d ⟨δ.val, s.val⟩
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
    congr 1; dsimp only [δ]; ring_nf
  rw [hpi, P.pairEncoded_encode]
  simp only [LinearMap.map_smul, LinearMap.smul_apply]

private noncomputable def qDbdhiCore (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (xGuess r : ℕ)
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
  rw [P.G₀.evalPowers_ofFn (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d)
      α (P.G₀.generator d) (degree n + 1) fCoeffs.tail hlen, P.pairEncoded_encode,
    LinearMap.map_smul, LinearMap.smul_apply, P.pair_generator]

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
    cases fCoeffs <;> simp
  have htail : (fCoeffs.map (Nat.cast : ℕ → ZMod q)).tail = fCoeffs.tail.map Nat.cast := by
    cases fCoeffs <;> rfl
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
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (hBq : B n ≤ P.G₀.order d)
    (hdeg : B n ≤ degree n) {xGuess r : ℕ} (hx : xGuess < B n)
    (hr0 : (r : ZMod (P.G₀.order d)) ≠ 0) (α : ZMod (P.G₀.order d)) (stateWord : List Bool) :
    let q := P.G₀.order d
    let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
    (PMF.uniformOfFintype (ZMod q)).bind (fun β =>
      ProbComp.eval (A.guess n
        (dyVrfSimChallengeWord P B ⟨n, d, powers₀, α • P.G₁.generator d, β • P.GT.generator d⟩
          xGuess r) stateWord)) =
    (PMF.uniformOfFintype (ZMod q)).bind fun β =>
      ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d)) stateWord) := by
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
          ⟨n, d, powers₀, α • P.G₁.generator d, β • P.GT.generator d⟩ xGuess r) stateWord)) =
      (PMF.uniformOfFintype (ZMod q)).bind fun β =>
        ProbComp.eval (A.guess n (P.GT.encode d ((e β) • P.GT.generator d)) stateWord) := by
    congr 1; funext β
    dsimp only [dyVrfSimChallengeWord, e, Equiv.coe_trans, Function.comp_apply,
      Equiv.mulLeft₀_apply]
    change ProbComp.eval (A.guess n (P.GT.add (d, P.GT.smul (d, (r * fCoeffs.headD 0) % q,
        P.GT.encode d (β • P.GT.generator d)),
        P.GT.smul (d, r, P.pairEncoded (d, _, _)))) stateWord) =
      ProbComp.eval (A.guess n (P.GT.encode d
        ((((r * fCoeffs.headD 0 : ℕ) : ZMod q) * β +
          (r : ZMod q) * Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast)) •
        P.GT.generator d)) stateWord)
    rw [hpair, P.GT.smul_encode, P.GT.smul_encode, P.GT.add_encode, smul_smul, smul_smul,
      ← add_smul, ZMod.natCast_mod]
  rw [heq]
  exact Cslib.Probability.PMF.uniformOfFintype_bind_equiv e
    (fun β => ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d)) stateWord))

private lemma qDbdhiCore_postChoose_bisim_eq (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (hBq : B n ≤ P.G₀.order d) (hdeg : B n ≤ degree n) {xGuess r : ℕ} (hx : xGuess < B n)
    (hr0 : (r : ZMod (P.G₀.order d)) ≠ 0) (s : ZMod (P.G₀.order d))
    (hα0 : s + (xGuess : ZMod (P.G₀.order d)) ≠ 0)
    (choice : WordChoice) (queried : List ℕ) :
    let q := P.G₀.order d
    let α := s + (xGuess : ZMod q)
    let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
    let fα := Polynomial.evalCoeffList α ((shiftedLinearPoly q (B n) xGuess none).map Nat.cast)
    let δ : ZMod q := (r : ZMod q) * fα
    (if decide (xGuess ∈ queried) || !(choice.xStar < B n) || !(choice.xStar == xGuess) then
      PMF.pure false
     else (PMF.uniformOfFintype (ZMod q)).bind fun β =>
       let z := if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d
       ProbComp.eval (A.guess n
         (dyVrfSimChallengeWord P B ⟨n, d, powers₀, α • P.G₁.generator d, z⟩ xGuess r)
         choice.stateWord)) =
    (if !(choice.xStar < B n) || decide (choice.xStar ∈ queried) || !(choice.xStar == xGuess) then
      PMF.pure false
     else if isReal then
       let yStar := (dyParams P d (δ • P.G₀.generator d)).eval s (choice.xStar : ZMod q)
       ProbComp.eval (A.guess n (P.GT.encode d yStar) choice.stateWord)
     else
       (PMF.uniformOfFintype (ZMod q)).bind fun β =>
         ProbComp.eval
           (A.guess n (P.GT.encode d (β • P.GT.generator d)) choice.stateWord)) := by
  intro q α powers₀ fα δ
  rcases eq_or_ne choice.xStar xGuess with hxEq | hxNe
  · rw [hxEq]
    by_cases hmem : xGuess ∈ queried
    · simp [hx, hmem]
    · simp only [hx, decide_true, Bool.not_true, hmem, decide_false, Bool.false_or,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      cases isReal
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact qDbdhiCore_challenge_random P A n d hBq hdeg hx hr0 α choice.stateWord
      · simp only [↓reduceIte, PMF.bind_const]
        exact congrArg (fun w => ProbComp.eval (A.guess n w choice.stateWord))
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
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (hdeg : B n ≤ degree n) {xGuess : ℕ} (hx : xGuess < B n)
    (s : ZMod (P.G₀.order d)) (r : ℕ)
    (hnobad : ¬ ∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0) :
    let q := P.G₀.order d
    let α := s + (xGuess : ZMod q)
    let fα := Polynomial.evalCoeffList α ((shiftedLinearPoly q (B n) xGuess none).map Nat.cast)
    let δ : ZMod q := (r : ZMod q) * fα
    let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
    let powersWords := powers₀.map (P.G₀.encode d)
    let pk : WordPublicKey :=
      ⟨P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d)⟩
    (PMF.uniformOfFintype (ZMod q)).bind (fun β =>
      qDbdhiCore P degree B A n d isReal xGuess r α β) =
      (ProbComp.eval
        (((A.choose n d pk).runState
          (dyVrfSimOracle P (B n) d xGuess r powersWords)).run false)).bind
        fun (choice, aborted) =>
          if aborted || !(choice.xStar < B n) || !(choice.xStar == xGuess) then PMF.pure false
          else (PMF.uniformOfFintype (ZMod q)).bind fun β =>
            let z := if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d
            ProbComp.eval (A.guess n
              (dyVrfSimChallengeWord P B ⟨n, d, powers₀, α • P.G₁.generator d, z⟩ xGuess r)
              choice.stateWord) := by
  intro q α fα δ powers₀ powersWords pk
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
      (ProbComp.eval
        (((A.choose n d pk).runState
          (dyVrfSimOracle P (B n) d xGuess r powersWords)).run false)).bind
        fun (choice, aborted) =>
          if aborted || !(choice.xStar < B n) || !(choice.xStar == xGuess) then PMF.pure false
          else
            let z := if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d
            ProbComp.eval (A.guess n
              (dyVrfSimChallengeWord P B ⟨n, d, powers₀, α • P.G₁.generator d, z⟩ xGuess r)
              choice.stateWord) := by
    intro β
    dsimp only [qDbdhiCore, dyVrfSimRunWithR]
    have hbadEq : dyVrfSimBad P B
        ⟨n, d, powers₀, α • P.G₁.generator d,
          if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d⟩ xGuess = false := by
      simpa only [dyVrfSimBad] using
        (qDbdhiCore_guard_eq P n d hdeg hx s).trans (decide_eq_false hnobad)
    rw [hbadEq]
    simp only [Bool.false_eq_true, ↓reduceIte, dyVrfSimPublicKey, dyVrfSimAfterChoose,
      ProbComp.eval_bind]
    have hpkEq :
        WordPublicKey.mk
          (P.G₀.smul (d, r, P.G₀.evalPowers (P.G₀.elemLenBound d) d
            (shiftedLinearPoly q (B n) xGuess none) powersWords))
          (P.G₁.add (d, P.G₁.encode d (α • P.G₁.generator d),
            P.G₁.smul (d, (q - xGuess % q) % q, P.G₁.encode d (P.G₁.generator d)))) = pk := by
      dsimp only [q, α, fα, δ, powersWords] at hg₀' hpk₁
      rw [hg₀', hpk₁]
    rw [hpkEq]
    congr 1; funext ⟨choice, aborted⟩
    by_cases hb : aborted || !(choice.xStar < B n) || !(choice.xStar == xGuess)
    · simp only [hb, ↓reduceIte, ProbComp.eval_pure]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rfl
  simp_rw [hL]
  rw [PMF.bind_comm]
  congr 1; funext ⟨choice, aborted⟩
  by_cases hb : aborted || !(choice.xStar < B n) || !(choice.xStar == xGuess)
  · simp only [hb, ↓reduceIte, PMF.bind_const]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]

private lemma if_val_eq_zero_natCast_ne_zero {q : ℕ} [Fact q.Prime] (r₀ : ZMod q) :
    ((if r₀.val = 0 then 1 else r₀.val : ℕ) : ZMod q) ≠ 0 := by
  let r := if r₀.val = 0 then 1 else r₀.val
  have hrpos : 0 < r := by dsimp only [r]; split_ifs <;> omega
  have hrlt : r < q := by
    dsimp only [r]; split_ifs
    · exact Nat.Prime.one_lt Fact.out
    · exact ZMod.val_lt r₀
  intro hz
  exact hrpos.ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hz) hrlt)

private lemma qDbdhiCore_eq_dyVrfCoreUnifAtGuess (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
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
      rw [hbadEq]; simp
    simp_rw [hbody]
    rw [PMF.bind_const]
    dsimp only [dyVrfCoreUnifAtGuess, dyVrfCoreBody]
    simp only [decide_eq_true hbad, Bool.or_true, ↓reduceIte]
  · have hnobad_α : α ≠ 0 := fun h => hbad ⟨xGuess, Finset.mem_range.mpr hx, h⟩
    have hnobad_f : fα ≠ 0 := fun h => hbad ((shiftedLinearPoly_bad_iff hx s).mp (Or.inl h))
    have hδ0 : δ ≠ 0 := mul_ne_zero hrz hnobad_f
    let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
    let powersWords := powers₀.map (P.G₀.encode d)
    let pk : WordPublicKey :=
      ⟨P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d)⟩
    rw [qDbdhiCore_bind_beta_swap P A n d isReal hdeg hx s r hbad]
    have hcondF : (!(B n ≤ P.G₀.order d) || decide (δ = 0) ||
        decide (∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0)) = false := by
      simp only [decide_eq_true (show B n ≤ P.G₀.order d from hBq), Bool.not_true,
        Bool.false_or, decide_eq_false hδ0,
        decide_eq_false (show ¬ ∃ j ∈ Finset.range (B n),
          s + (j : ZMod (P.G₀.order d)) = 0 from hbad)]
    dsimp only [dyVrfCoreUnifAtGuess, dyVrfCoreBody]
    rw [hcondF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hbisim := (runState_dyVrfOracle_bisim P (B n) d ⟨δ.val, s.val⟩ pk
      xGuess r powersWords
      (fun xq hxq hne => dyVrfSimReply_eq_wordEval P n d hdeg hxq hne s hbad)
      (fun (choice, aborted) =>
        if aborted || !(choice.xStar < B n) || !(choice.xStar == xGuess) then PMF.pure false
        else (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          let z := if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d
          ProbComp.eval (A.guess n
            (dyVrfSimChallengeWord P B ⟨n, d, powers₀, α • P.G₁.generator d, z⟩ xGuess r)
            choice.stateWord))
      (fun _ => by simp) (A.choose n d pk)).symm
    rw [hbisim]
    congr 1; funext ⟨choice, queried⟩
    exact qDbdhiCore_postChoose_bisim_eq P A n d isReal hBq hdeg hx hrz s hnobad_α choice queried

private lemma dyVrfCoreUnifAtGuess_eq_pure_false_of_bad (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (xGuess : ℕ)
    (δ s : ZMod (P.G₀.order d))
    (hbad : ∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0) :
    dyVrfCoreUnifAtGuess P B A n d isReal xGuess δ s = PMF.pure false := by
  dsimp only [dyVrfCoreUnifAtGuess, dyVrfCoreBody]
  rw [decide_eq_true hbad]
  simp only [Bool.or_true, ↓reduceIte]

private lemma qDbdhiSlice_advantage_le (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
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
    rw [PMF.bind_comm,
      ← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addRight (xGuess : ZMod q))]
    congr 1; funext s; congr 1; funext r₀
    rw [show (Equiv.addRight (xGuess : ZMod q)) s = s + (xGuess : ZMod q) from rfl,
      qDbdhiCore_eq_dyVrfCoreUnifAtGuess P A n d isReal hBq hdeg hx s r₀, natCast_ite_val_eq_ite]
  rw [hshift, PMF.bind_comm (PMF.uniformOfFintype (ZMod q)) (PMF.uniformOfFintype (ZMod q))
    (dyVrfCoreUnifAtGuess P B A n d isReal xGuess)]
  peel_binds s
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
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) : Game :=
  let q := P.G₀.order d
  (PMF.uniformOfFintype (ZMod q)).bind fun α =>
    (PMF.uniformOfFintype (ZMod q)).bind fun β =>
      if !(0 < B n && B n ≤ q) then PMF.pure false
      else
        (ProbComp.eval (ProbComp.sampleDyadicIndex (B n - 1))).bind fun xGuess =>
          if !(xGuess < B n) then PMF.pure false
          else
            (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
              qDbdhiCore P degree B A n d isReal xGuess (if rRaw = 0 then 1 else rRaw) α β

private noncomputable def qDbdhiAtDescUnifR (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) : Game :=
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

private lemma qDbdhiAtDesc_sampleExp_slice (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (xGuess : ℕ) :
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
  have hcomm :
      ((PMF.uniformOfFintype (ZMod q)).bind fun r₀ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)).bind fun β =>
            qDbdhiCore P degree B A n d isReal xGuess (if r₀.val = 0 then 1 else r₀.val) α β) =
      (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          (PMF.uniformOfFintype (ZMod q)).bind fun r₀ =>
            qDbdhiCore P degree B A n d isReal xGuess (if r₀.val = 0 then 1 else r₀.val) α β := by
    pmf_swap
  rw [hcomm]
  peel_binds α β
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
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) :
    Game.advantage (qDbdhiAtDesc P degree B A n d isReal)
      (qDbdhiAtDescUnifR P degree B A n d isReal) ≤ 1 / 2 ^ n := by
  let q := P.G₀.order d
  dsimp only [qDbdhiAtDesc, qDbdhiAtDescUnifR]
  by_cases hcond : 0 < B n ∧ B n ≤ q
  · have hc' : (0 < B n && B n ≤ P.G₀.order d) = true := Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hcond.1, decide_eq_true hcond.2⟩
    simp only [hc', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hcommL :
        ((PMF.uniformOfFintype (ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)).bind fun β =>
            (ProbComp.eval (ProbComp.sampleDyadicIndex (B n - 1))).bind fun xGuess =>
              if !(xGuess < B n) then PMF.pure false
              else (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
                qDbdhiCore P degree B A n d isReal xGuess (if rRaw = 0 then 1 else rRaw) α β) =
        (ProbComp.eval (ProbComp.sampleDyadicIndex (B n - 1))).bind fun xGuess =>
          (PMF.uniformOfFintype (ZMod q)).bind fun α =>
            (PMF.uniformOfFintype (ZMod q)).bind fun β =>
              if !(xGuess < B n) then PMF.pure false
              else (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
                qDbdhiCore P degree B A n d isReal xGuess (if rRaw = 0 then 1 else rRaw) α β := by
      pmf_swap
    rw [hcommL]
    peel_binds xGuess
    by_cases hx : xGuess < B n
    · simp only [hx, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact qDbdhiAtDesc_sampleExp_slice P degree B A n d isReal xGuess
    · simp [hx, PMF.bind_const]
  · have hcf : (0 < B n && B n ≤ P.G₀.order d) = false := by
      rw [Bool.and_eq_false_iff]; simpa [decide_eq_false_iff_not] using not_and_or.mp hcond
    simp [hcf, PMF.bind_const]

private noncomputable def dyVrfGuessDesc (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) : Game :=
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
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (hdeg : B n ≤ degree n) :
    Game.advantage (dyVrfGuessDesc P B A n d isReal) (qDbdhiAtDesc P degree B A n d isReal) ≤
      1 / 2 ^ n + (P.G₀.order d : ℝ≥0)⁻¹ := by
  let q := P.G₀.order d
  have h1 :
      Game.advantage (dyVrfGuessDesc P B A n d isReal)
        (qDbdhiAtDescUnifR P degree B A n d isReal) ≤ (q : ℝ≥0)⁻¹ := by
    dsimp only [dyVrfGuessDesc, qDbdhiAtDescUnifR]
    by_cases hcond : 0 < B n ∧ B n ≤ q
    · have hc' : (0 < B n && B n ≤ P.G₀.order d) = true := Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true hcond.1, decide_eq_true hcond.2⟩
      simp only [hc', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      peel_binds xGuess
      by_cases hx : xGuess < B n
      · simp only [hx, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [Game.advantage_comm]
        exact qDbdhiSlice_advantage_le P A n d isReal hcond.2 hdeg hx
      · simp [hx]
    · have hcf : (0 < B n && B n ≤ P.G₀.order d) = false := by
        rw [Bool.and_eq_false_iff]; simpa [decide_eq_false_iff_not] using not_and_or.mp hcond
      simp [hcf]
  game_trans [qDbdhiAtDescUnifR P degree B A n d isReal]
    using [h1, qDbdhiAtDesc_sampleExp_advantage_le P degree B A n d isReal]

private noncomputable def dyVrfCoreUnifDesc (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
      dyVrfCoreUnif P B A n d isReal δ s

private lemma dyVrfGuess_sum_fin_eq (B M : ℕ) [NeZero M] (hBM : B ≤ M)
    (μ : PMF (WordChoice × List ℕ))
    (tail : WordChoice × List ℕ → Game) :
    ((PMF.uniformOfFintype (Fin M)).bind fun i =>
      if !(i.val < B) then PMF.pure false
      else μ.bind fun res =>
        if !(res.1.xStar < B) || decide (res.1.xStar ∈ res.2) || !(res.1.xStar == i.val) then
          PMF.pure false
        else tail res) true =
      (M : ℝ≥0∞)⁻¹ *
        (μ.bind fun res =>
          if !(res.1.xStar < B) || decide (res.1.xStar ∈ res.2) then PMF.pure false
          else tail res) true := by
  have hpull0 :
      ((PMF.uniformOfFintype (Fin M)).bind fun i =>
        if !(i.val < B) then PMF.pure false
        else μ.bind fun res =>
          if !(res.1.xStar < B) || decide (res.1.xStar ∈ res.2) || !(res.1.xStar == i.val) then
            PMF.pure false
          else tail res) =
      (PMF.uniformOfFintype (Fin M)).bind fun i =>
        μ.bind fun res =>
          if !(i.val < B) then PMF.pure false
          else if !(res.1.xStar < B) || decide (res.1.xStar ∈ res.2) ||
              !(res.1.xStar == i.val) then
            PMF.pure false
          else tail res := by
    congr 1; funext i
    by_cases hi : i.val < B <;> simp [hi, PMF.bind_const]
  rw [hpull0, PMF.bind_comm, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun ⟨choice, queried⟩ => ?_
  rw [mul_left_comm]
  congr 1
  by_cases hbad : !(choice.xStar < B) || decide (choice.xStar ∈ queried)
  · simp only [hbad, Bool.true_or, ↓reduceIte, PMF.bind_apply, tsum_fintype,
      PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.pure_apply, Bool.true_eq_false,
      ite_self, mul_zero, Finset.sum_const_zero]
  · have hlt : choice.xStar < B := by by_contra h; simp [h] at hbad
    let i₀ : Fin M := ⟨choice.xStar, lt_of_lt_of_le hlt hBM⟩
    simp only [hbad, Bool.false_eq_true, ↓reduceIte, PMF.bind_apply, tsum_fintype,
      PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [Finset.sum_eq_single i₀]
    · simp [i₀, hlt]
    · intro i _ hne
      have hval : choice.xStar ≠ i.val := fun h => hne (Fin.ext h.symm)
      simp [beq_eq_false_iff_ne.mpr hval]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem

private lemma dyVrfCoreUnifDesc_eq_pure_false (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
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
    cases !(B n ≤ P.G₀.order d) || decide (δ = 0) ||
        decide (∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine (congrArg (PMF.bind _) ?_).trans (PMF.bind_const _ _)
      funext ⟨_, _⟩; simp [h0]
    · rfl
  · have hnot : ¬ (B n ≤ P.G₀.order d) := fun h => hcond ⟨hpos, h⟩
    simp [dyVrfCoreUnif, dyVrfCoreBody, hnot]

private lemma dyVrfGuessDesc_apply_true_eq (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) :
    dyVrfGuessDesc P B A n d isReal true =
      (dyadicSize (B n - 1) : ℝ≥0∞)⁻¹ * dyVrfCoreUnifDesc P B A n d isReal true := by
  let q := P.G₀.order d
  by_cases hcond : 0 < B n ∧ B n ≤ q
  · have hc' : (0 < B n && B n ≤ P.G₀.order d) = true := Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hcond.1, decide_eq_true hcond.2⟩
    have hBM : B n ≤ dyadicSize (B n - 1) := by have hlt := lt_dyadicSize (B n - 1); omega
    have hpull :
        (fun i : Fin (dyadicSize (B n - 1)) =>
          if !(i.val < B n) then PMF.pure false
          else (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
              dyVrfCoreUnifAtGuess P B A n d isReal i.val δ s) =
        fun i =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
              if !(i.val < B n) then PMF.pure false
              else dyVrfCoreUnifAtGuess P B A n d isReal i.val δ s := by
      funext i
      by_cases hi : i.val < B n <;> simp [hi, PMF.bind_const]
    dsimp only [dyVrfGuessDesc, dyVrfCoreUnifDesc]
    simp only [hc', Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def]
    rw [hpull, PMF.bind_comm, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun δ => ?_
    rw [mul_left_comm]
    congr 1
    rw [PMF.bind_comm, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun s => ?_
    rw [mul_left_comm]
    congr 1
    by_cases houter :
        (!(B n ≤ P.G₀.order d) || decide (δ = 0) ||
          decide (∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0)) = true
    · dsimp only [dyVrfCoreUnifAtGuess, dyVrfCoreUnif, dyVrfCoreBody]
      simp only [houter, ↓reduceIte, ite_self, PMF.bind_const, PMF.pure_apply,
        Bool.true_eq_false, mul_zero]
    · simp only [Bool.not_eq_true] at houter
      dsimp only [dyVrfCoreUnifAtGuess, dyVrfCoreUnif, dyVrfCoreBody]
      simp only [houter, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
      exact dyVrfGuess_sum_fin_eq (B n) (dyadicSize (B n - 1)) hBM _ _
  · have hcf : (0 < B n && B n ≤ P.G₀.order d) = false := by
      rw [Bool.and_eq_false_iff]; simpa [decide_eq_false_iff_not] using not_and_or.mp hcond
    rw [dyVrfCoreUnifDesc_eq_pure_false P B A n d isReal hcond]
    dsimp only [dyVrfGuessDesc]
    simp [hcf]

private lemma qDbdhiGame_eq_bind_qDbdhiAtDesc (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary P) (n : ℕ) (isReal : Bool) :
    (if isReal then P.qDbdhiRealGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n
     else P.qDbdhiRandomGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n) =
      (setup n).bind fun d => qDbdhiAtDesc P degree B A n d isReal := by
  cases isReal
  · simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [qDbdhiRandomGame, dyVrfToQDBDHIDistinguisher, qDbdhiAtDesc, qDbdhiCore,
      dyVrfSimWithGuess]
    congr 1; funext d
    congr 1; funext α
    congr 1; funext β
    simp only [apply_ite ProbComp.eval, ProbComp.eval_bind, ProbComp.eval_pure, Bool.false_eq_true,
      ↓reduceIte]
  · simp only [↓reduceIte]
    dsimp only [qDbdhiRealGame, dyVrfToQDBDHIDistinguisher, qDbdhiAtDesc, qDbdhiCore,
      dyVrfSimWithGuess]
    congr 1; funext d
    congr 1; funext α
    refine (PMF.bind_const (PMF.uniformOfFintype (ZMod (P.G₀.order d))) _).symm.trans ?_
    congr 1; funext β
    simp only [apply_ite ProbComp.eval, ProbComp.eval_bind, ProbComp.eval_pure, ↓reduceIte]

private lemma dyVrfCoreUnif_advantage_le_scaled (P : PairingGroupFamily) (B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary P) (n : ℕ) :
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
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary P) (n : ℕ) (hB0 : B n = 0) (isReal : Bool) :
    (if isReal then dyVrfRealGame P B setup A n else dyVrfIdealGame P B setup A n) =
      PMF.pure false := by
  have hexp (d : P.G₀.Desc) :
      ProbComp.eval (dyVrfExperimentAt P (B n) n A isReal d) = PMF.pure false := by
    cases isReal <;>
      simp only [dyVrfExperimentAt, dyVrfRealExperiment, dyVrfIdealExperiment, ↓reduceIte,
        Bool.false_eq_true, hB0, Nat.not_lt_zero, decide_false, Bool.not_false, Bool.true_or,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  cases isReal <;>
    simpa only [↓reduceIte, Bool.false_eq_true, dyVrfRealGame, dyVrfIdealGame, Game.withSetup,
      dyVrfExperimentAt] using
      (congrArg (PMF.bind (setup n)) (funext hexp)).trans (PMF.bind_const _ _)

private lemma dyVrfInner_coreUnif_per_desc (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (hpos : 0 < B n) (isReal : Bool) :
    Game.advantage
      (ProbComp.eval (dyVrfExperimentAt P (B n) n A isReal d))
      (dyVrfCoreUnifDesc P B A n d isReal) ≤
      2 / 2 ^ n + 2 * (B n : ℝ≥0) * (P.G₀.order d : ℝ≥0)⁻¹ := by
  refine (Game.advantage_triangle _
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ₀ =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
        dyVrfCoreGame P B A n d isReal δ₀ s) _).trans ?_
  calc _ ≤ (2 / 2 ^ n + (B n : ℝ≥0) / P.G₀.order d) + (B n : ℝ≥0) / P.G₀.order d :=
        add_le_add (dyVrfInner_core_advantage_le P B A n d isReal)
          (dyVrfCore_unif_advantage_le P B A n d isReal hpos)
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
          gcongr; exact ENNReal.inv_le_one.mpr hq1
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
      _ = ∑' d, (setup d * (a : ℝ≥0∞) + setup d * ((b : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹)) :=
          tsum_congr fun _ => mul_add _ _ _
      _ = (a : ℝ≥0∞) + (b : ℝ≥0∞) * E := by
          rw [tsum_add, ENNReal.tsum_mul_right, setup.tsum_coe, one_mul, hE]
          congr 1; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ => by ring
  simpa only [ENNReal.toNNReal_coe, ENNReal.toNNReal_add ENNReal.coe_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hE_top), ENNReal.toNNReal_mul] using
    ENNReal.toNNReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top hE_top⟩)
      hstep

private lemma dyVrfGame_coreUnif_advantage_le (P : PairingGroupFamily) (B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary P) (n : ℕ) (hpos : 0 < B n) (isReal : Bool) :
    Game.advantage
      (if isReal then dyVrfRealGame P B setup A n else dyVrfIdealGame P B setup A n)
      ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d isReal) ≤
      2 / 2 ^ n +
        2 * (B n : ℝ≥0) * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
  have hgame :
      (if isReal then dyVrfRealGame P B setup A n else dyVrfIdealGame P B setup A n) =
        (setup n).bind fun d => ProbComp.eval (dyVrfExperimentAt P (B n) n A isReal d) := by
    cases isReal <;> rfl
  rw [hgame]
  exact advantage_bind_le_add_mul_expected_inv_order P (setup n) _ _
    (2 / 2 ^ n) (2 * B n) fun d => dyVrfInner_coreUnif_per_desc P B A n d hpos isReal

private lemma dyVrfGuess_advantage_le (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary P) (n : ℕ)
    (hdeg : B n ≤ degree n) :
    Game.advantage
      ((setup n).bind fun d => dyVrfGuessDesc P B A n d true)
      ((setup n).bind fun d => dyVrfGuessDesc P B A n d false) ≤
      2 / 2 ^ n + 2 * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal +
        Game.advantage
          (P.qDbdhiRealGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)
          (P.qDbdhiRandomGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n) := by
  have hG (isReal : Bool) :
      Game.advantage
        ((setup n).bind fun d => dyVrfGuessDesc P B A n d isReal)
        ((setup n).bind fun d => qDbdhiAtDesc P degree B A n d isReal) ≤
        1 / 2 ^ n + 1 * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal :=
    advantage_bind_le_add_mul_expected_inv_order P (setup n) _ _ (1 / 2 ^ n) 1 fun d => by
      simpa only [one_mul] using
        dyVrfGuessDesc_qDbdhiAtDesc_advantage_le P degree B A n d isReal hdeg
  have hR := qDbdhiGame_eq_bind_qDbdhiAtDesc P degree B setup A n true
  have hI := qDbdhiGame_eq_bind_qDbdhiAtDesc P degree B setup A n false
  simp only [↓reduceIte, Bool.false_eq_true] at hR hI
  rw [hR, hI]
  game_trans
    [((setup n).bind fun d => qDbdhiAtDesc P degree B A n d true),
     ((setup n).bind fun d => qDbdhiAtDesc P degree B A n d false)]
    using [hG true, le_rfl, hG false]

/-- Explicit single-parameter security bound reducing the distinguishing advantage between
`dyVrfRealGame` and `dyVrfIdealGame` (no post-challenge oracle queries) to the `q`-DBDHI
distinguishing advantage of `dyVrfToQDBDHIDistinguisher P B A` plus statistical and expected
inverse group-order error terms. -/
theorem dyVrf_advantage_le (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary P) (n : ℕ)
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
        Game.advantage (dyVrfIdealGame P B setup A n)
          ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d false) ≤
          2 / 2 ^ n + 2 * (B n : ℝ≥0) * invOrd := by
      simpa using dyVrfGame_coreUnif_advantage_le P B setup A n hpos false
    have hMid :
        Game.advantage
          ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d true)
          ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d false) ≤
        (dyadicSize (B n - 1) : ℝ≥0) *
          (2 / 2 ^ n + 2 * invOrd +
            Game.advantage
              (P.qDbdhiRealGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)
              (P.qDbdhiRandomGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)) := by
      rw [dyVrfCoreUnif_advantage_le_scaled]
      exact mul_le_mul_of_nonneg_left (dyVrfGuess_advantage_le P setup A n hdeg) zero_le
    game_trans
      [((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d true),
       ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d false)]
      using [hRle, hMid, hIle]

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
1. **No post-challenge oracle queries:** `VRFAdversary.guess` receives `yStarWord` and `stateWord`
   only, with no evaluation oracle (unlike Definition 1(3) and Theorem 2's Guess stage).
2. **Randomized base in `pk`:** `dyWordKeyGen` puts a fresh random nonzero base `δ • g₀` in
   `pk.baseWord` (`sk = ⟨δ, s⟩`) instead of a fixed global generator `g₀`, with `dyWordVerify`
   rejecting `pk.baseWord = encode d 0`.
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
  have hinv := hQDBDHI.negligible_expected_inv_order
  intro A hA
  have hadvQ := hQDBDHI _ (dyVrfToQDBDHIDistinguisher_isPPT P hB hA)
  have hle := hdeg.mono fun n hdegn => dyVrf_advantage_le P setup A n hdegn
  negligible eventually hle

end Cslib.Crypto.PairingGroupFamily
