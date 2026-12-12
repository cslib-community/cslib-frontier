/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Tactic.RealizePPT

/-!
# Randomized-Base Word-Level Dodis–Yampolskiy VRF and Security Games

This module formalizes an **original** randomized-base word-level Verifiable Random Function
(`dyWordKeyGen`, `dyWordEvalWithProof`, `dyWordVerify`) over an asymmetric `PairingGroupFamily`,
certifies its polynomial-time and strict-PPT complexity over structured key and output records
(`WordSecretKey`, `WordPublicKey`, `WordKeyPair`, `WordEvalOutput`), proves completeness and
unconditional word-level uniqueness via `Cslib.Crypto.DodisYampolskiyVRF`, and defines the
adaptive pseudorandomness games without post-challenge oracle queries (`dyVrfRealGame`,
`dyVrfIdealGame`).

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

## Main results

- `Cslib.Crypto.DodisYampolskiyVRF.dyParams_target_ne_zero`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyParams_leftNondegenerate`
- `Cslib.Crypto.DodisYampolskiyVRF.isPPTOn_dyWordKeyGen`
- `Cslib.Crypto.DodisYampolskiyVRF.computableInPolyTime_dyWordEvalWithProof`
- `Cslib.Crypto.DodisYampolskiyVRF.computableInPolyTime_dyWordVerify`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordEvalWithProof_eq_evalWithProof`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordVerify_iff_verify`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordVerify_dyWordEvalWithProof`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordVerify_unique`

## Implementation notes

- **Randomized base and unconditional uniqueness:** `dyWordKeyGen` samples a nonzero base scalar
  `δ` and places `δ • g₀` in `pk.baseWord`; `dyWordVerify` explicitly checks
  `pk.baseWord != P.G₀.encode d 0` so uniqueness holds unconditionally for every decodable
  `(g₀', pk₁)` without needing external key-validity side conditions.
- **Word-to-algebra correspondence:** `dyWordEvalWithProof_eq_evalWithProof` and
  `dyWordVerify_iff_verify` translate bit-string operations directly into
  `Cslib.Crypto.DodisYampolskiyVRF.Params` over `dyParams P d g₀'`, keeping downstream proofs
  completely algebraic.
- **No post-challenge queries:** `VRFAdversary.guess` is a plain `ProbComp Bool` rather than an
  oracle computation, matching the pre-challenge pseudorandomness reduction in
  `CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security.Reduction`.
-/

public section

open Turing.MultiTapeTM Cslib.Probability Cslib.Crypto
open scoped ENNReal NNReal

namespace Cslib.Crypto.DodisYampolskiyVRF

open PairingGroupFamily

/-! ### Word-level records and encodings -/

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
  · -- Non-singular input: match Fermat inversion in `ZMod q` against `Params.proof` and `eval`.
    have hmod : (sk.secretExp + x) % P.G₀.order d ≠ 0 := fun h0 =>
      hadd ((mod_eq_zero_iff_zmod_add_eq_zero (q := P.G₀.order d) sk.secretExp x).mp h0)
    rw [ite_eq_right hmod, ite_eq_right hadd]
    simp only [Option.map_some, Option.some.injEq, WordEvalOutput.mk.injEq]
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
      rw [P.G₀.smul_encode, hinv]
      rfl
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

/-! ### Adaptive VRF pseudorandomness experiment (no post-challenge queries) -/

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
  choose : ℕ → P.G₀.Desc → WordPublicKey → FunctionOracleComp Unit WordChoice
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

end Cslib.Crypto.DodisYampolskiyVRF
