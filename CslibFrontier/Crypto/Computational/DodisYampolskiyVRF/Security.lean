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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import Mathlib.FieldTheory.Finite.Basic

/-!
# Word-Level Dodis-Yampolskiy VRF and Adaptive Pseudorandomness from `q`-DBDHI

This module formalizes the word-level algorithms (`dyWordKeyGen`, `dyWordEvalWithProof`,
`dyWordVerify`) for the Dodis-Yampolskiy Verifiable Random Function over an asymmetric
`PairingGroupFamily`, certifies their polynomial-time / strict-PPT complexity, bridges their
correctness and uniqueness to `Cslib.Crypto.DodisYampolskiyVRF`, and reduces adaptive VRF
pseudorandomness on `{0, ..., B n - 1}` to the `q`-DBDHI assumption.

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
- `Cslib.Crypto.PairingGroupFamily.QDBDHI.dyVrfSecure`
-/

public section

open Turing.MultiTapeTM Cslib.Probability Cslib.Crypto
open scoped ENNReal NNReal

namespace Cslib.Crypto.DodisYampolskiyVRF

open PairingGroupFamily

/-! ### Algebraic parameter bridge and word-level Dodis-Yampolskiy VRF -/

/-- Algebraic `DodisYampolskiyVRF.Params` induced by a pairing group family `P` at parameters `d`
with base element `g₀' : P.G₀.Carrier d` and generator `P.G₁.generator d`. -/
@[expose] def dyParams (P : PairingGroupFamily) (d : P.G₀.Desc) (g₀' : P.G₀.Carrier d) :
    Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) where
  pair := P.pair d
  g₁ := g₀'
  g₂ := P.G₁.generator d

/-- Whenever `g₀' = δ • g₀` with `δ ≠ 0`, the induced target `(dyParams P d g₀').target` is
nonzero. -/
theorem dyParams_target_ne_zero (P : PairingGroupFamily) (d : P.G₀.Desc)
    {δ : ZMod (P.G₀.order d)} (hδ : δ ≠ 0) :
    (dyParams P d (δ • P.G₀.generator d)).target ≠ 0 := by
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

/-- Word-level key generation for the Dodis-Yampolskiy VRF: samples `δ ∈ {1, ..., q - 1}` and
`s ∈ {0, ..., q - 1}` via `sampleExp`, outputting `((δ, s), (δ • g₀, s • g₁))`. -/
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

/-- Word-level VRF verification checking `pair π (pk₁ + x • g₁) = pair g₀' g₁` and
`pair π g₁ = y`. -/
@[expose] def dyWordVerify (P : PairingGroupFamily) (d : P.G₀.Desc) (pk : List Bool × List Bool)
    (x : ℕ) (yWord piWord : List Bool) : Bool :=
  let g₁Word := P.G₁.encode d (P.G₁.generator d)
  let pkPlusX := P.G₁.add (d, pk.2, P.G₁.smul (d, x, g₁Word))
  let targetWord := P.pairEncoded (d, pk.1, g₁Word)
  (P.pairEncoded (d, piWord, pkPlusX) == targetWord) &&
    (P.pairEncoded (d, piWord, g₁Word) == yWord)

private lemma computableInPolyTime_encProdBits {α : Type} {encIn : α ↪ List Bool}
    {f g : α → List Bool} (hf : ComputableInPolyTime f encIn encBits)
    (hg : ComputableInPolyTime g encIn encBits) :
    ComputableInPolyTime (fun x => encProd encBits encBits (f x, g x)) encIn encBits :=
  (hf.prod hg).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_encDescBitsPair (P : PairingGroupFamily)
    {α : Type} {encIn : α ↪ List Bool}
    {fd : α → P.G₀.Desc} {f1 f2 : α → List Bool}
    (hfd : ComputableInPolyTime fd encIn P.G₀.encDesc)
    (hf1 : ComputableInPolyTime f1 encIn encBits)
    (hf2 : ComputableInPolyTime f2 encIn encBits) :
    ComputableInPolyTime
      (fun x => encProd P.G₀.encDesc (encProd encBits encBits) (fd x, (f1 x, f2 x)))
      encIn encBits :=
  (hfd.prod (hf1.prod hf2)).of_enc_eq fun _ => rfl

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
  have hd : ComputableInPolyTime
      (fun p : P.G₀.Desc × (List Bool × List Bool) × ℕ × List Bool × List Bool => p.1)
      E P.G₀.encDesc := by fun_prop
  have hpk1 : ComputableInPolyTime
      (fun p : P.G₀.Desc × (List Bool × List Bool) × ℕ × List Bool × List Bool => p.2.1.1)
      E encBits := by fun_prop
  have hpk2 : ComputableInPolyTime
      (fun p : P.G₀.Desc × (List Bool × List Bool) × ℕ × List Bool × List Bool => p.2.1.2)
      E encBits := by fun_prop
  have hxNat : ComputableInPolyTime
      (fun p : P.G₀.Desc × (List Bool × List Bool) × ℕ × List Bool × List Bool => p.2.2.1)
      E encNat := by fun_prop
  have hy : ComputableInPolyTime
      (fun p : P.G₀.Desc × (List Bool × List Bool) × ℕ × List Bool × List Bool => p.2.2.2.1)
      E encBits := by fun_prop
  have hpi : ComputableInPolyTime
      (fun p : P.G₀.Desc × (List Bool × List Bool) × ℕ × List Bool × List Bool => p.2.2.2.2)
      E encBits := by fun_prop
  have hg₁ := P.G₁.toFamily.computableInPolyTime_encode_generator hd
  have hx := P.G₁.computableInPolyTime_smul.comp (hd.prod (hxNat.prod hg₁))
  have hpkx := P.G₁.computableInPolyTime_add.comp (hd.prod (hpk2.prod hx))
  have htgt := P.computableInPolyTime_pairEncoded.comp (hd.prod (hpk1.prod hg₁))
  have hp₁ := P.computableInPolyTime_pairEncoded.comp (hd.prod (hpi.prod hpkx))
  have hp₂ := P.computableInPolyTime_pairEncoded.comp (hd.prod (hpi.prod hg₁))
  exact ComputableInPolyTime.bool_and' (hp₁.beq htgt) (hp₂.beq hy)

private lemma powMod_sub_two_zmod {q : ℕ} [Fact q.Prime] (u : ZMod q) (hu : u ≠ 0) :
    (powMod q u.val (q - 2) : ZMod q) = u⁻¹ := by
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  rw [powMod_of_ne_zero hq, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val]
  have h1 : u * u ^ (q - 2) = 1 := by
    calc u * u ^ (q - 2) = u ^ (1 + (q - 2)) := by rw [pow_add, pow_one]
      _ = u ^ (q - 1) := by congr 1; omega
      _ = 1 := ZMod.pow_card_sub_one_eq_one hu
  exact (inv_eq_of_mul_eq_one_right h1).symm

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

/-- Exact equivalence between word-level `dyWordVerify` and algebraic `Params.verify`. -/
theorem dyWordVerify_iff_verify (P : PairingGroupFamily) (d : P.G₀.Desc)
    (g₀' : P.G₀.Carrier d) (pk₁ : P.G₁.Carrier d) (x : ℕ)
    (y : P.GT.Carrier d) (π : P.G₀.Carrier d) :
    dyWordVerify P d (P.G₀.encode d g₀', P.G₁.encode d pk₁) x
      (P.GT.encode d y) (P.G₀.encode d π) = true ↔
      (dyParams P d g₀').verify pk₁ (x : ZMod (P.G₀.order d)) y π := by
  dsimp only [dyWordVerify, dyParams, Params.verify, Params.target]
  rw [P.G₁.smul_encode, P.G₁.add_encode, P.pairEncoded_encode, P.pairEncoded_encode,
    P.pairEncoded_encode, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
    (P.GT.encode_injective d).eq_iff, (P.GT.encode_injective d).eq_iff]

/-- Word-level completeness: any output of `dyWordEvalWithProof` passes `dyWordVerify`. -/
theorem dyWordVerify_dyWordEvalWithProof (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sk : ℕ × ℕ) (g₀' : P.G₀.Carrier d) (x : ℕ) {yWord piWord : List Bool}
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
  exact (dyWordVerify_iff_verify P d g₀' _ x _ _).mpr ((dyParams P d g₀').verify_eval_proof hadd)

/-- Word-level uniqueness for decoded verification tuples under honest-form public keys. -/
theorem dyWordVerify_unique (P : PairingGroupFamily) (d : P.G₀.Desc)
    {δ : ZMod (P.G₀.order d)} (hδ : δ ≠ 0) (s : ZMod (P.G₀.order d)) (x : ℕ)
    {y₁ y₂ : P.GT.Carrier d} {π₁ π₂ : P.G₀.Carrier d}
    (hv₁ : dyWordVerify P d
      (P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d))
      x (P.GT.encode d y₁) (P.G₀.encode d π₁) = true)
    (hv₂ : dyWordVerify P d
      (P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d))
      x (P.GT.encode d y₂) (P.G₀.encode d π₂) = true) :
    P.GT.encode d y₁ = P.GT.encode d y₂ ∧ P.G₀.encode d π₁ = P.G₀.encode d π₂ := by
  rw [dyWordVerify_iff_verify] at hv₁ hv₂
  change (dyParams P d (δ • P.G₀.generator d)).verify ((dyParams P d (δ • P.G₀.generator d)).pk s)
    (x : ZMod _) y₁ π₁ at hv₁
  change (dyParams P d (δ • P.G₀.generator d)).verify ((dyParams P d (δ • P.G₀.generator d)).pk s)
    (x : ZMod _) y₂ π₂ at hv₂
  obtain ⟨hy, hpi⟩ := (dyParams P d (δ • P.G₀.generator d)).verify_unique
    (dyParams_leftNondegenerate P d _) (dyParams_target_ne_zero P d hδ) s (x : ZMod _) hv₁ hv₂
  exact ⟨congrArg _ hy, congrArg _ hpi⟩

/-! ### Adaptive VRF pseudorandomness experiment and `q`-DBDHI reduction -/

/-- An adaptive VRF distinguisher: `choose` adaptively queries a VRF evaluation oracle on binary
words and outputs a challenge index `xStar` together with state bits; `guess` receives the
challenge value word and state bits and outputs a decision bit. -/
structure VRFAdversary where
  /-- Adaptive query phase outputting `(xStar, stateWord)`. -/
  choose : ℕ → List Bool → WordOracleComp Unit (ℕ × List Bool)
  /-- Distinguishing phase given `(yStarWord, stateWord)`. -/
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

/-- Real adaptive VRF pseudorandomness game on `{0, ..., B n - 1}`: `yStarWord` is the genuine
VRF evaluation at `xStar` whenever `xStar < B n`, `xStar ∉ queried`, and `dyWordEvalWithProof` is
defined at `xStar`. -/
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

/-- Ideal adaptive VRF pseudorandomness game on `{0, ..., B n - 1}`: `yStarWord` is a fresh
uniform target-group element `β • gT` whenever `xStar < B n`, `xStar ∉ queried`, and
`dyWordEvalWithProof` is defined at `xStar`. -/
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

/-- Deterministic oracle reply computed by the `q`-DBDHI simulator on query `xq < B n` with
`xq ≠ xGuess`. -/
@[expose] def dyVrfSimReply (P : PairingGroupFamily) (B : ℕ → ℕ) (n : ℕ) (d : P.G₀.Desc)
    (xGuess r : ℕ) (powersWords : List (List Bool)) (xq : ℕ) : List Bool :=
  let q := P.G₀.order d
  let xqUnary := min (B n) xq
  let qCoeffs := shiftedLinearPoly q (B n) xGuess (some xqUnary)
  let piWord := P.G₀.smul (d, r, evalPowers₀ P d qCoeffs powersWords)
  let yWord := P.pairEncoded (d, piWord, P.G₁.encode d (P.G₁.generator d))
  encProd encBits encBits (yWord, piWord)

/-- Stateful oracle used by the `q`-DBDHI reduction to simulate VRF evaluation queries while
recording whether the guessed challenge `xGuess` was queried. -/
@[expose] def dyVrfSimOracle (P : PairingGroupFamily) (B : ℕ → ℕ) (n : ℕ) (d : P.G₀.Desc)
    (xGuess r : ℕ) (powersWords : List (List Bool)) :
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

/-- Uniform strict PPT `q`-DBDHI distinguisher constructed from an adaptive VRF adversary `A`. -/
@[expose] noncomputable def dyVrfToQDBDHIDistinguisher (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) : P.QDBDHIDistinguisher :=
  fun n d powers₀ u₁ z => do
    let q := P.G₀.order d
    if !(0 < B n && B n ≤ q) then
      return false
    else
      let xGuess ← ProbComp.sampleDyadicIndex (B n - 1)
      if !(xGuess < B n) then
        return false
      else
        let rRaw ← P.G₀.sampleExp n d
        let r := if rRaw = 0 then 1 else rRaw
        let powersWords := powers₀.map (P.G₀.encode d)
        let fCoeffs := shiftedLinearPoly q (B n) xGuess none
        let g₀Raw := evalPowers₀ P d fCoeffs powersWords
        let u₁Word := P.G₁.encode d u₁
        if g₀Raw == P.G₀.encode d 0 || u₁Word == P.G₁.encode d 0 then
          return false
        else
          let g₁Word := P.G₁.encode d (P.G₁.generator d)
          let g₀'Word := P.G₀.smul (d, r, g₀Raw)
          let pk₁Word := P.G₁.add (d, u₁Word, P.G₁.smul (d, (q - xGuess % q) % q, g₁Word))
          let inWord := encProd P.G₀.encDesc (encProd encBits encBits) (d, (g₀'Word, pk₁Word))
          let ((xStar, stateWord), aborted) ←
            ((ProbOracleComp.runState (A.choose n inWord)
              (dyVrfSimOracle P B n d xGuess r powersWords)).run false)
          if aborted || !(xStar < B n) || !(xStar == xGuess) then
            return false
          else
            let f₀ := fCoeffs.headD 0
            let gCoeffs := fCoeffs.tail
            let pairGWord := P.pairEncoded (d, evalPowers₀ P d gCoeffs powersWords, g₁Word)
            let zWord := P.GT.encode d z
            let yStarWord := P.GT.add (d, P.GT.smul (d, (r * f₀) % q, zWord),
              P.GT.smul (d, r, pairGWord))
            A.guess n (yStarWord, stateWord)

/-! ### Strict PPT certification for `dyVrfToQDBDHIDistinguisher` -/

private abbrev SimCaller (P : PairingGroupFamily) := (QDBDHIInput P × ℕ) × ℕ

private def simCallerEnc (P : PairingGroupFamily) : SimCaller P ↪ List Bool :=
  encProd (encProd P.encQDBDHIInput encUnary) encNat

private lemma computableInPolyTime_dyVrfSimReply (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun p : SimCaller P × List Bool =>
        dyVrfSimReply P B p.1.1.1.secParam p.1.1.1.groupParameters p.1.1.2 p.1.2
          (p.1.1.1.powers₀.map (P.G₀.encode p.1.1.1.groupParameters)) (ofBits p.2))
      (encProd (simCallerEnc P) encBits) encBits := by
  unfold dyVrfSimReply simCallerEnc
  let E := encProd (encProd (encProd P.encQDBDHIInput encUnary) encNat) encBits
  have hxIn : ComputableInPolyTime (fun p : SimCaller P × List Bool => p.1.1.1)
      E P.encQDBDHIInput := by fun_prop
  have hd : ComputableInPolyTime
      (fun p : SimCaller P × List Bool => p.1.1.1.groupParameters) E P.G₀.encDesc := by fun_prop
  have hr : ComputableInPolyTime (fun p : SimCaller P × List Bool => p.1.2) E encNat := by
    fun_prop
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hbound : ComputableInPolyTime (fun p : SimCaller P × List Bool => B p.1.1.1.secParam)
      E encUnary := by fun_prop
  have hxGuess : ComputableInPolyTime (fun p : SimCaller P × List Bool => p.1.1.2)
      E encUnary := by fun_prop
  have hxq : ComputableInPolyTime
      (fun p : SimCaller P × List Bool => min (B p.1.1.1.secParam) (ofBits p.2)) E encUnary :=
    ComputableInPolyTime.binary_min_unary' hbound (by fun_prop)
  have hskip := (ComputableInPolyTime.optionSome encUnary).comp hxq
  have hqCoeffs := computableInPolyTime_shiftedLinearPoly
    (fun p => (P.G₀.prime_order p.1.1.1.groupParameters).pos) hq hbound hxGuess hskip
  have hpowers := (encQDBDHIInput_powers₀_bits P).comp hxIn
  have heval := computableInPolyTime_evalPowers₀ P hd hqCoeffs hpowers
    (fun p pw hpw => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hpw; exact ⟨u, rfl⟩)
  have hpi := P.G₀.computableInPolyTime_smul.comp (hd.prod (hr.prod heval))
  have hg₁ := P.G₁.toFamily.computableInPolyTime_encode_generator hd
  have hy := P.computableInPolyTime_pairEncoded.comp (hd.prod (hpi.prod hg₁))
  exact computableInPolyTime_encProdBits hy hpi

private def dyVrfSimInput (P : PairingGroupFamily) (B : ℕ → ℕ) (caller : SimCaller P) :
    List Bool :=
  let x := caller.1.1
  let d := x.groupParameters
  let q := P.G₀.order d
  let powersWords := x.powers₀.map (P.G₀.encode d)
  let fCoeffs := shiftedLinearPoly q (B x.secParam) caller.1.2 none
  let g₀Raw := evalPowers₀ P d fCoeffs powersWords
  let g₁Word := P.G₁.encode d (P.G₁.generator d)
  let g₀'Word := P.G₀.smul (d, caller.2, g₀Raw)
  let pk₁Word := P.G₁.add (d, P.G₁.encode d x.leftOne,
    P.G₁.smul (d, (q - caller.1.2 % q) % q, g₁Word))
  encProd P.G₀.encDesc (encProd encBits encBits) (d, (g₀'Word, pk₁Word))

private lemma computableInPolyTime_dyVrfPrep (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun caller : SimCaller P => (caller.1.1.secParam, dyVrfSimInput P B caller))
      (simCallerEnc P) (encProd encUnary encBits) := by
  unfold dyVrfSimInput simCallerEnc
  let E := encProd (encProd P.encQDBDHIInput encUnary) encNat
  have hxIn : ComputableInPolyTime (fun c : SimCaller P => c.1.1) E P.encQDBDHIInput := by
    fun_prop
  have hn : ComputableInPolyTime (fun c : SimCaller P => c.1.1.secParam) E encUnary := by
    fun_prop
  have hd : ComputableInPolyTime (fun c : SimCaller P => c.1.1.groupParameters) E P.G₀.encDesc := by
    fun_prop
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hbound : ComputableInPolyTime (fun c : SimCaller P => B c.1.1.secParam) E encUnary := by
    fun_prop
  have hxGuess : ComputableInPolyTime (fun c : SimCaller P => c.1.2) E encUnary := by fun_prop
  have hr : ComputableInPolyTime (fun c : SimCaller P => c.2) E encNat := by fun_prop
  have hxBin := ComputableInPolyTime.unary_to_binary.comp hxGuess
  have hnone : ComputableInPolyTime (fun _ : SimCaller P => (none : Option ℕ)) E
      (encSilentOption encUnary) :=
    ComputableInPolyTime.const (encOut := encSilentOption encUnary) none
  have hfCoeffs := computableInPolyTime_shiftedLinearPoly
    (fun c => (P.G₀.prime_order c.1.1.groupParameters).pos) hq hbound hxGuess hnone
  have hpowers := (encQDBDHIInput_powers₀_bits P).comp hxIn
  have hg₀Raw := computableInPolyTime_evalPowers₀ P hd hfCoeffs hpowers
    (fun c pw hpw => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hpw; exact ⟨u, rfl⟩)
  have hg₀' := P.G₀.computableInPolyTime_smul.comp (hd.prod (hr.prod hg₀Raw))
  have hg₁ := P.G₁.toFamily.computableInPolyTime_encode_generator hd
  have hneg := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sub' hq (ComputableInPolyTime.binary_mod' hxBin hq)) hq
  have hshift := P.G₁.computableInPolyTime_smul.comp (hd.prod (hneg.prod hg₁))
  have hu₁ := encQDBDHIInput_leftOne_polyTime P hxIn
  have hpk₁ := P.G₁.computableInPolyTime_add.comp (hd.prod (hu₁.prod hshift))
  have hin := computableInPolyTime_encDescBitsPair P hd hg₀' hpk₁
  exact hn.prod hin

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
    have hcond1 := ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.binary_add' hxq (.const 1)) hbBin
    have hcond2 := ComputableInPolyTime.decide_eq' hxq hxGuess
    have harg : ComputableInPolyTime
        (fun h : SimCaller P × (Unit × List Bool) × Bool => (h.1, h.2.1.2))
        (encProd (encProd (encProd P.encQDBDHIInput encUnary) encNat)
          (encProd (encProd (encFinEnum Unit) encBits) encBool))
        (encProd (simCallerEnc P) encBits) := by
      unfold simCallerEnc; fun_prop
    have hrep' := hreply.comp harg
    have hstate : ComputableInPolyTime
        (fun h : SimCaller P × (Unit × List Bool) × Bool => h.2.2)
        (encProd (encProd (encProd P.encQDBDHIInput encUnary) encNat)
          (encProd (encProd (encFinEnum Unit) encBits) encBool)) encBool := by fun_prop
    have hnone := (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod hstate
    exact ComputableInPolyTime.ite_decide hcond1
      (ComputableInPolyTime.ite_decide hcond2 (ComputableInPolyTime.const ([], true))
        (hrep'.prod hstate))
      hnone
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
        (ProbOracleComp.runState (A.choose x.secParam (dyVrfSimInput P B caller))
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
    (prepare := fun caller : SimCaller P => (caller.1.1.secParam, dyVrfSimInput P B caller))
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
        let x := q.1.1.1
        let d := x.groupParameters
        let order := P.G₀.order d
        let fCoeffs := shiftedLinearPoly order (B x.secParam) q.1.1.2 none
        let g₁Word := P.G₁.encode d (P.G₁.generator d)
        let pairGWord := P.pairEncoded (d,
          evalPowers₀ P d fCoeffs.tail (x.powers₀.map (P.G₀.encode d)), g₁Word)
        let zWord := P.GT.encode d x.targetChallenge
        let yStarWord := P.GT.add (d, P.GT.smul (d, (q.1.2 * fCoeffs.headD 0) % order, zWord),
          P.GT.smul (d, q.1.2, pairGWord))
        (x.secParam, (yStarWord, q.2.1.2)))
      (encProd (simCallerEnc P) (encProd (encProd encNat encBits) encBool))
      (encProd encUnary (encProd encBits encBits)) := by
  unfold simCallerEnc
  let E := encProd (encProd (encProd P.encQDBDHIInput encUnary) encNat)
    (encProd (encProd encNat encBits) encBool)
  have hxIn : ComputableInPolyTime (fun q : SimCaller P × (ℕ × List Bool) × Bool => q.1.1.1)
      E P.encQDBDHIInput := by fun_prop
  have hn : ComputableInPolyTime
      (fun q : SimCaller P × (ℕ × List Bool) × Bool => q.1.1.1.secParam) E encUnary := by
    fun_prop
  have hd : ComputableInPolyTime
      (fun q : SimCaller P × (ℕ × List Bool) × Bool => q.1.1.1.groupParameters)
      E P.G₀.encDesc := by fun_prop
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hbound : ComputableInPolyTime
      (fun q : SimCaller P × (ℕ × List Bool) × Bool => B q.1.1.1.secParam) E encUnary := by
    fun_prop
  have hxGuess : ComputableInPolyTime
      (fun q : SimCaller P × (ℕ × List Bool) × Bool => q.1.1.2) E encUnary := by fun_prop
  have hr : ComputableInPolyTime (fun q : SimCaller P × (ℕ × List Bool) × Bool => q.1.2)
      E encNat := by fun_prop
  have hst : ComputableInPolyTime (fun q : SimCaller P × (ℕ × List Bool) × Bool => q.2.1.2)
      E encBits := by fun_prop
  have hnone : ComputableInPolyTime
      (fun _ : SimCaller P × (ℕ × List Bool) × Bool => (none : Option ℕ))
      E (encSilentOption encUnary) :=
    ComputableInPolyTime.const (encOut := encSilentOption encUnary) none
  have hfCoeffs := computableInPolyTime_shiftedLinearPoly
    (fun q => (P.G₀.prime_order q.1.1.1.groupParameters).pos) hq hbound hxGuess hnone
  have htail := (ComputableInPolyTime.listTail encNat).comp hfCoeffs
  have hf0 := (ComputableInPolyTime.headD (encA := encNat) 0).comp hfCoeffs
  have hgEval := computableInPolyTime_evalPowers₀ P hd htail
    ((encQDBDHIInput_powers₀_bits P).comp hxIn)
    (fun q pw hpw => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hpw; exact ⟨u, rfl⟩)
  have hg₁ := P.G₁.toFamily.computableInPolyTime_encode_generator hd
  have hpairG := P.computableInPolyTime_pairEncoded.comp (hd.prod (hgEval.prod hg₁))
  have hz := encQDBDHIInput_targetChallenge_polyTime P hxIn
  have hsmul1 := P.GT.computableInPolyTime_smul.comp
    (hd.prod ((ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hr hf0) hq).prod hz))
  have hsmul2 := P.GT.computableInPolyTime_smul.comp (hd.prod (hr.prod hpairG))
  have hyStar := P.GT.computableInPolyTime_add.comp (hd.prod (hsmul1.prod hsmul2))
  exact hn.prod (hyStar.prod hst)

private lemma isPPTOn_dyVrfAfterChoose (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary)
    {A : VRFAdversary} (hA : A.IsPPT) :
    IsPPTOn (encProd (simCallerEnc P) (encProd (encProd encNat encBits) encBool)) encBool
      (fun q : SimCaller P × (ℕ × List Bool) × Bool =>
        let x := q.1.1.1
        let d := x.groupParameters
        let order := P.G₀.order d
        let powersWords := x.powers₀.map (P.G₀.encode d)
        let fCoeffs := shiftedLinearPoly order (B x.secParam) q.1.1.2 none
        let g₁Word := P.G₁.encode d (P.G₁.generator d)
        if q.2.2 || !(q.2.1.1 < B x.secParam) || !(q.2.1.1 == q.1.1.2) then
          pure false
        else
          let f₀ := fCoeffs.headD 0
          let gCoeffs := fCoeffs.tail
          let pairGWord := P.pairEncoded (d, evalPowers₀ P d gCoeffs powersWords, g₁Word)
          let zWord := P.GT.encode d x.targetChallenge
          let yStarWord := P.GT.add (d, P.GT.smul (d, (q.1.2 * f₀) % order, zWord),
            P.GT.smul (d, q.1.2, pairGWord))
          A.guess x.secParam (yStarWord, q.2.1.2)) := by
  have hguessIn := computableInPolyTime_dyVrfGuessIn P hB
  unfold simCallerEnc
  let E := encProd (encProd (encProd P.encQDBDHIInput encUnary) encNat)
    (encProd (encProd encNat encBits) encBool)
  have hcond : ComputableInPolyTime
      (fun q : SimCaller P × (ℕ × List Bool) × Bool =>
        q.2.2 || !(decide (q.2.1.1 + 1 ≤ B q.1.1.1.secParam)) || !(q.2.1.1 == q.1.1.2))
      E encBool := by
    have hxStar : ComputableInPolyTime
        (fun q : SimCaller P × (ℕ × List Bool) × Bool => q.2.1.1) E encNat := by fun_prop
    have hboundBin : ComputableInPolyTime
        (fun q : SimCaller P × (ℕ × List Bool) × Bool => B q.1.1.1.secParam) E encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hxGuessBin : ComputableInPolyTime
        (fun q : SimCaller P × (ℕ × List Bool) × Bool => q.1.1.2) E encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hlt := ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.binary_add' hxStar (.const 1)) hboundBin
    have heq := hxStar.beq hxGuessBin
    have hab : ComputableInPolyTime
        (fun q : SimCaller P × (ℕ × List Bool) × Bool => q.2.2) E encBool := by fun_prop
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
      (fun q : (QDBDHIInput P × ℕ) × ℕ =>
        let d := q.1.1.groupParameters
        let powersWords := q.1.1.powers₀.map (P.G₀.encode d)
        let fCoeffs := shiftedLinearPoly (P.G₀.order d) (B q.1.1.secParam) q.1.2 none
        evalPowers₀ P d fCoeffs powersWords == P.G₀.encode d 0 ||
          P.G₁.encode d q.1.1.leftOne == P.G₁.encode d 0)
      (encProd (encProd P.encQDBDHIInput encUnary) encNat) encBool := by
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
  have hnone : ComputableInPolyTime (fun _ : (QDBDHIInput P × ℕ) × ℕ => (none : Option ℕ))
      E (encSilentOption encUnary) :=
    ComputableInPolyTime.const (encOut := encSilentOption encUnary) none
  have hf := computableInPolyTime_shiftedLinearPoly
    (fun q : (QDBDHIInput P × ℕ) × ℕ => (P.G₀.prime_order q.1.1.groupParameters).pos)
    hq hbound hxGuess hnone
  have hev := computableInPolyTime_evalPowers₀ P hd hf
    ((encQDBDHIInput_powers₀_bits P).comp hxIn)
    (fun q pw hpw => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hpw; exact ⟨u, rfl⟩)
  have hzero0 : ComputableInPolyTime
      (fun q : (QDBDHIInput P × ℕ) × ℕ => P.G₀.encode q.1.1.groupParameters 0) E encBits :=
    (P.G₀.computableInPolyTime_smul_comp hd (.const 0)
      (P.G₀.computableInPolyTime_encode_generator hd)).of_enc_eq fun q => by
        simp only [encBits_apply]; rw [P.G₀.smul_encode, Nat.cast_zero, zero_smul]
  have hzero1 : ComputableInPolyTime
      (fun q : (QDBDHIInput P × ℕ) × ℕ => P.G₁.encode q.1.1.groupParameters 0) E encBits :=
    (P.G₁.toFamily.computableInPolyTime_smul_comp hd (.const 0)
      (P.G₁.toFamily.computableInPolyTime_encode_generator hd)).of_enc_eq fun q => by
        simp only [encBits_apply]; rw [P.G₁.smul_encode, Nat.cast_zero, zero_smul]
  exact ComputableInPolyTime.bool_or' (hev.beq hzero0)
    ((encQDBDHIInput_leftOne_polyTime P hxIn).beq hzero1)

private lemma isPPTOn_dyVrfRStep (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary)
    {A : VRFAdversary} (hA : A.IsPPT) :
    IsPPTOn (encProd P.encQDBDHIInput encUnary) encBool
      (fun p : QDBDHIInput P × ℕ => do
        let rRaw ← P.G₀.sampleExp p.1.secParam p.1.groupParameters
        let r := if rRaw = 0 then 1 else rRaw
        let d := p.1.groupParameters
        let q := P.G₀.order d
        let powersWords := p.1.powers₀.map (P.G₀.encode d)
        let fCoeffs := shiftedLinearPoly q (B p.1.secParam) p.2 none
        let g₀Raw := evalPowers₀ P d fCoeffs powersWords
        let u₁Word := P.G₁.encode d p.1.leftOne
        if g₀Raw == P.G₀.encode d 0 || u₁Word == P.G₁.encode d 0 then
          return false
        else
          let g₁Word := P.G₁.encode d (P.G₁.generator d)
          let g₀'Word := P.G₀.smul (d, r, g₀Raw)
          let pk₁Word := P.G₁.add (d, u₁Word, P.G₁.smul (d, (q - p.2 % q) % q, g₁Word))
          let inWord := encProd P.G₀.encDesc (encProd encBits encBits) (d, (g₀'Word, pk₁Word))
          let ((xStar, stateWord), aborted) ←
            ((ProbOracleComp.runState (A.choose p.1.secParam inWord)
              (dyVrfSimOracle P B p.1.secParam d p.2 r powersWords)).run false)
          if aborted || !(xStar < B p.1.secParam) || !(xStar == p.2) then
            return false
          else
            let f₀ := fCoeffs.headD 0
            let gCoeffs := fCoeffs.tail
            let pairGWord := P.pairEncoded (d, evalPowers₀ P d gCoeffs powersWords, g₁Word)
            let zWord := P.GT.encode d p.1.targetChallenge
            let yStarWord := P.GT.add (d, P.GT.smul (d, (r * f₀) % q, zWord),
              P.GT.smul (d, r, pairGWord))
            A.guess p.1.secParam (yStarWord, stateWord)) := by
  have hrun := IsPPTOn.bind_pair (isPPTOn_dyVrfSimRun P hB hA.1)
    (isPPTOn_dyVrfAfterChoose P hB hA)
  have hsamp : IsPPTOn (encProd P.encQDBDHIInput encUnary) encNat
      (fun p : QDBDHIInput P × ℕ => P.G₀.sampleExp p.1.secParam p.1.groupParameters) := by
    fun_prop
  refine IsPPTOn.bind_pair hsamp (second := fun q : (QDBDHIInput P × ℕ) × ℕ =>
    let r := if q.2 = 0 then 1 else q.2
    let d := q.1.1.groupParameters
    let order := P.G₀.order d
    let powersWords := q.1.1.powers₀.map (P.G₀.encode d)
    let fCoeffs := shiftedLinearPoly order (B q.1.1.secParam) q.1.2 none
    let g₀Raw := evalPowers₀ P d fCoeffs powersWords
    let u₁Word := P.G₁.encode d q.1.1.leftOne
    if g₀Raw == P.G₀.encode d 0 || u₁Word == P.G₁.encode d 0 then
      return false
    else do
      let g₁Word := P.G₁.encode d (P.G₁.generator d)
      let g₀'Word := P.G₀.smul (d, r, g₀Raw)
      let pk₁Word :=
        P.G₁.add (d, u₁Word, P.G₁.smul (d, (order - q.1.2 % order) % order, g₁Word))
      let inWord := encProd P.G₀.encDesc (encProd encBits encBits) (d, (g₀'Word, pk₁Word))
      let ((xStar, stateWord), aborted) ←
        ((ProbOracleComp.runState (A.choose q.1.1.secParam inWord)
          (dyVrfSimOracle P B q.1.1.secParam d q.1.2 r powersWords)).run false)
      if aborted || !(xStar < B q.1.1.secParam) || !(xStar == q.1.2) then
        return false
      else
        let f₀ := fCoeffs.headD 0
        let gCoeffs := fCoeffs.tail
        let pairGWord := P.pairEncoded (d, evalPowers₀ P d gCoeffs powersWords, g₁Word)
        let zWord := P.GT.encode d q.1.1.targetChallenge
        let yStarWord := P.GT.add (d, P.GT.smul (d, (r * f₀) % order, zWord),
          P.GT.smul (d, r, pairGWord))
        A.guess q.1.1.secParam (yStarWord, stateWord)) ?_
  let E := encProd (encProd P.encQDBDHIInput encUnary) encNat
  have hq2 : ComputableInPolyTime (fun q : (QDBDHIInput P × ℕ) × ℕ => q.2) E encNat := by
    fun_prop
  have hrDet : ComputableInPolyTime
      (fun q : (QDBDHIInput P × ℕ) × ℕ => (q.1, if q.2 = 0 then 1 else q.2))
      E (simCallerEnc P) := by
    unfold simCallerEnc
    exact (ComputableInPolyTime.fst _ _).prod
      (ComputableInPolyTime.ite_decide (.decide_eq' hq2 (.const 0)) (.const 1) hq2)
  have hcond := computableInPolyTime_dyVrfSimGuard P hB
  exact (IsPPTOn.ite (hcond.of_enc_eq fun _ => congrArg encBool Bool.decide_eq_true)
    (ComputableInPolyTime.const (encIn := E) (encOut := encBool) false).isPPTOn
    (IsPPTOn.preprocess hrun hrDet)).congr fun q => by
      dsimp only [dyVrfSimInput]

private lemma computableInPolyTime_dyVrfBoundsCond (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun x : QDBDHIInput P =>
        decide ((!(0 < B x.secParam && B x.secParam ≤ P.G₀.order x.groupParameters)) = true))
      P.encQDBDHIInput encBool := by
  have hpos : ComputableInPolyTime
      (fun x : QDBDHIInput P => decide (1 ≤ B x.secParam)) P.encQDBDHIInput encBool := by
    have hB' : ComputableInPolyTime (fun x : QDBDHIInput P => B x.secParam)
        P.encQDBDHIInput encUnary := by fun_prop
    exact ComputableInPolyTime.unary_le' (.const 1) hB'
  have hle : ComputableInPolyTime
      (fun x : QDBDHIInput P => decide (B x.secParam ≤ P.G₀.order x.groupParameters))
      P.encQDBDHIInput encBool :=
    ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
      (P.G₀.computableInPolyTime_order.comp (by fun_prop))
  exact (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and' hpos hle)).of_enc_eq
    fun _ => congrArg encBool (by simp only [Nat.lt_iff_add_one_le, zero_add]; rfl)

/-- The `q`-DBDHI distinguisher `dyVrfToQDBDHIDistinguisher P B A` is uniform strict PPT whenever
`B` is computable in polynomial time in unary and `A` satisfies `VRFAdversary.IsPPT`. -/
theorem dyVrfToQDBDHIDistinguisher_isPPT (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) {A : VRFAdversary} (hA : A.IsPPT) :
    (dyVrfToQDBDHIDistinguisher P B A).IsPPT := by
  unfold QDBDHIDistinguisher.IsPPT dyVrfToQDBDHIDistinguisher
  refine IsPPTOn.ite (computableInPolyTime_dyVrfBoundsCond P hB) (by fun_prop) ?_
  refine IsPPTOn.bind_pair (isPPTOn_sampleDyadicIndex (by fun_prop))
    (second := fun p : QDBDHIInput P × ℕ =>
      if !(p.2 < B p.1.secParam) then
        return false
      else do
        let rRaw ← P.G₀.sampleExp p.1.secParam p.1.groupParameters
        let r := if rRaw = 0 then 1 else rRaw
        let d := p.1.groupParameters
        let order := P.G₀.order d
        let powersWords := p.1.powers₀.map (P.G₀.encode d)
        let fCoeffs := shiftedLinearPoly order (B p.1.secParam) p.2 none
        let g₀Raw := evalPowers₀ P d fCoeffs powersWords
        let u₁Word := P.G₁.encode d p.1.leftOne
        if g₀Raw == P.G₀.encode d 0 || u₁Word == P.G₁.encode d 0 then
          return false
        else do
          let g₁Word := P.G₁.encode d (P.G₁.generator d)
          let g₀'Word := P.G₀.smul (d, r, g₀Raw)
          let pk₁Word :=
            P.G₁.add (d, u₁Word, P.G₁.smul (d, (order - p.2 % order) % order, g₁Word))
          let inWord := encProd P.G₀.encDesc (encProd encBits encBits) (d, (g₀'Word, pk₁Word))
          let ((xStar, stateWord), aborted) ←
            ((ProbOracleComp.runState (A.choose p.1.secParam inWord)
              (dyVrfSimOracle P B p.1.secParam d p.2 r powersWords)).run false)
          if aborted || !(xStar < B p.1.secParam) || !(xStar == p.2) then
            return false
          else
            let f₀ := fCoeffs.headD 0
            let gCoeffs := fCoeffs.tail
            let pairGWord := P.pairEncoded (d, evalPowers₀ P d gCoeffs powersWords, g₁Word)
            let zWord := P.GT.encode d p.1.targetChallenge
            let yStarWord := P.GT.add (d, P.GT.smul (d, (r * f₀) % order, zWord),
              P.GT.smul (d, r, pairGWord))
            A.guess p.1.secParam (yStarWord, stateWord)) ?_
  have hp2 : ComputableInPolyTime (fun p : QDBDHIInput P × ℕ => p.2)
      (encProd P.encQDBDHIInput encUnary) encUnary := by fun_prop
  have hpB : ComputableInPolyTime (fun p : QDBDHIInput P × ℕ => B p.1.secParam)
      (encProd P.encQDBDHIInput encUnary) encUnary := by fun_prop
  have hcond2 : ComputableInPolyTime
      (fun p : QDBDHIInput P × ℕ => decide ((!(p.2 < B p.1.secParam)) = true))
      (encProd P.encQDBDHIInput encUnary) encBool :=
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_lt' hp2 hpB)).of_enc_eq
      fun _ => congrArg encBool Bool.decide_eq_true
  exact IsPPTOn.ite hcond2 (by fun_prop) (isPPTOn_dyVrfRStep P hB hA)

/-! ### Oracle bisimulation and concrete advantage bound -/

private lemma dyVrfSimOracle_aborted_true {α : Type} (P : PairingGroupFamily) (B : ℕ → ℕ)
    (n : ℕ) (d : P.G₀.Desc) (xGuess r : ℕ) (powersWords : List (List Bool)) :
    ∀ (prog : WordOracleComp Unit α) (res : α × Bool),
      res ∈ (ProbComp.eval
        ((ProbOracleComp.runState prog
          (dyVrfSimOracle P B n d xGuess r powersWords)).run true)).support →
      res.2 = true := by
  intro prog res hres
  rw [ProbOracleComp.eval_runState] at hres
  refine ProbOracleComp.runWith_invariant
    (fun q s => ProbComp.eval (dyVrfSimOracle P B n d xGuess r powersWords q s))
    (fun b => b = true) (fun q s hs a s' h => ?_) prog true rfl res.1 res.2 hres
  subst hs
  dsimp only [dyVrfSimOracle] at h
  split_ifs at h <;>
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at h <;>
    rw [(Prod.mk.inj h).2]

private lemma dyVrfSimOracle_bind_aborted_eq {α : Type} (P : PairingGroupFamily) (B : ℕ → ℕ)
    (n : ℕ) (d : P.G₀.Desc) (xGuess r : ℕ) (powersWords : List (List Bool))
    (f : α × Bool → Game) (hf : ∀ a, f (a, true) = PMF.pure false)
    (prog : WordOracleComp Unit α) :
    (ProbComp.eval
      ((ProbOracleComp.runState prog
        (dyVrfSimOracle P B n d xGuess r powersWords)).run true)).bind f =
      PMF.pure false := by
  ext b; simp only [PMF.bind_apply]
  have hsum : ∑' res,
      (ProbComp.eval ((ProbOracleComp.runState prog
        (dyVrfSimOracle P B n d xGuess r powersWords)).run true)) res * f res b =
      ∑' res,
      (ProbComp.eval ((ProbOracleComp.runState prog
        (dyVrfSimOracle P B n d xGuess r powersWords)).run true)) res * PMF.pure false b := by
    refine tsum_congr fun res => ?_
    by_cases hmem : res ∈ (ProbComp.eval ((ProbOracleComp.runState prog
        (dyVrfSimOracle P B n d xGuess r powersWords)).run true)).support
    · rw [show res = (res.1, true) from Prod.ext rfl
          (dyVrfSimOracle_aborted_true P B n d xGuess r powersWords prog res hmem), hf res.1]
    · simp only [PMF.mem_support_iff, not_not] at hmem
      simp [hmem]
  rw [hsum, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private lemma dyVrfOracle_bisim_abort {α : Type} (P : PairingGroupFamily) (B : ℕ → ℕ)
    (n : ℕ) (d : P.G₀.Desc) (sk : ℕ × ℕ) (pkWord : List Bool × List Bool)
    (xGuess r : ℕ) (powersWords : List (List Bool))
    (f : α × Bool → Game) (hf : ∀ a, f (a, true) = PMF.pure false)
    (t : List Bool → WordOracleComp Unit α) (queried : List ℕ)
    (ih : ∀ a q ab, ab = decide (xGuess ∈ q) →
      (ProbComp.eval ((ProbOracleComp.runState (t a)
        (dyVrfOracle P B n d sk pkWord)).run q)).bind
        (fun res => f (res.1, decide (xGuess ∈ res.2))) =
      (ProbComp.eval ((ProbOracleComp.runState (t a)
        (dyVrfSimOracle P B n d xGuess r powersWords)).run ab)).bind f) :
    (ProbComp.eval ((match dyWordEvalWithProof P d sk pkWord xGuess with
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
      simp only [StateT.run_bind, hL, hR, ProbComp.eval_bind, ProbComp.eval_map,
        PMF.bind_map, PMF.bind_bind]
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

private lemma sampleExp_lt_order (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {a : ℕ} (ha : a ∈ (ProbComp.eval (P.G₀.sampleExp n d)).support) :
    a < P.G₀.order d := by
  simp only [PrimeOrderGroupFamily.sampleExp, ProbComp.sampleModNat, ProbComp.eval_map,
    PMF.mem_support_map_iff] at ha
  obtain ⟨b, _, rfl⟩ := ha
  exact Nat.mod_lt b (P.G₀.prime_order d).pos

private noncomputable def dyVrfCoreGame (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (δ₀ s : ZMod (P.G₀.order d)) : Game :=
  let q := P.G₀.order d
  if ∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0 then
    PMF.pure false
  else
    let δ : ZMod q := if δ₀ = 0 then 1 else δ₀
    let pkWord := (P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d))
    let inWord := encProd P.G₀.encDesc (encProd encBits encBits) (d, pkWord)
    (ProbComp.eval ((ProbOracleComp.runState (A.choose n inWord)
      (dyVrfOracle P B n d (δ.val, s.val) pkWord)).run [])).bind fun res =>
      if !(res.1.1 < B n) || decide (res.1.1 ∈ res.2) then
        PMF.pure false
      else if isReal then
        let yStar := (dyParams P d (δ • P.G₀.generator d)).eval s (res.1.1 : ZMod q)
        ProbComp.eval (A.guess n (P.GT.encode d yStar, res.1.2))
      else
        (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d), res.1.2))

private noncomputable def dyVrfCoreMid (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (δ₀ s : ZMod (P.G₀.order d)) : Game :=
  let q := P.G₀.order d
  let δ : ZMod q := if δ₀ = 0 then 1 else δ₀
  let pkWord := (P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d))
  let inWord := encProd P.G₀.encDesc (encProd encBits encBits) (d, pkWord)
  (ProbComp.eval ((ProbOracleComp.runState (A.choose n inWord)
    (dyVrfOracle P B n d (δ.val, s.val) pkWord)).run [])).bind fun res =>
    if !(res.1.1 < B n) || decide (res.1.1 ∈ res.2) then
      PMF.pure false
    else
      match dyWordEvalWithProof P d (δ.val, s.val) pkWord res.1.1 with
      | none => PMF.pure false
      | some (yStarWord, _) =>
        if isReal then ProbComp.eval (A.guess n (yStarWord, res.1.2))
        else (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d), res.1.2))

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
  ext b; simp only [PMF.bind_apply]
  refine tsum_congr fun δRaw => ?_
  by_cases hδ : δRaw ∈ (ProbComp.eval (P.G₀.sampleExp n d)).support
  · congr 1
    refine tsum_congr fun sRaw => ?_
    by_cases hs : sRaw ∈ (ProbComp.eval (P.G₀.sampleExp n d)).support
    · have hδlt := sampleExp_lt_order P n d hδ
      have hslt := sampleExp_lt_order P n d hs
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
      simp only [hδlt, hslt, and_self, ↓reduceIte, dyVrfCoreMid, PMF.bind_apply, hval1, hval2,
        P.G₀.smul_encode, P.G₁.smul_encode, hδz]
    · simp only [PMF.mem_support_iff, not_not] at hs
      simp [hs]
  · simp only [PMF.mem_support_iff, not_not] at hδ
    simp [hδ]

private lemma uniform_zmod_agree_apply_le {q : ℕ} [NeZero q] (bad : Finset (ZMod q))
    (g₁ g₂ : ZMod q → Game) (hagree : ∀ s, s ∉ bad → g₁ s = g₂ s) :
    ((PMF.uniformOfFintype (ZMod q)).bind g₁) true ≤
      ((PMF.uniformOfFintype (ZMod q)).bind g₂) true + (bad.card : ℝ≥0∞) / q := by
  rw [PMF.bind_apply, PMF.bind_apply]
  have hsum : ∑' s : ZMod q, (PMF.uniformOfFintype (ZMod q)) s * g₁ s true ≤
      ∑' s : ZMod q, ((PMF.uniformOfFintype (ZMod q)) s * g₂ s true +
        if s ∈ bad then (q : ℝ≥0∞)⁻¹ else 0) := by
    refine tsum_le_tsum fun s => ?_
    by_cases hs : s ∈ bad
    · simp only [hs, ↓reduceIte, PMF.uniformOfFintype_apply, ZMod.card]
      exact le_add_of_nonneg_of_le zero_le
        (mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _))
    · simp [hagree s hs, hs]
  refine hsum.trans_eq ?_
  rw [tsum_add, tsum_fintype, tsum_fintype]
  simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]

private lemma uniform_zmod_agree_le {q : ℕ} [NeZero q] (bad : Finset (ZMod q))
    (g₁ g₂ : ZMod q → Game) (hagree : ∀ s, s ∉ bad → g₁ s = g₂ s) :
    Game.advantage ((PMF.uniformOfFintype (ZMod q)).bind g₁)
      ((PMF.uniformOfFintype (ZMod q)).bind g₂) ≤ (bad.card : ℝ≥0) / q := by
  have hle1 := uniform_zmod_agree_apply_le bad g₁ g₂ hagree
  have hle2 := uniform_zmod_agree_apply_le bad g₂ g₁ fun s hs => (hagree s hs).symm
  have hne_top : ((bad.card : ℝ≥0∞) / q) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hadv := Game.advantage_le_of_apply_le hne_top hle1 hle2
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hadv
  exact NNReal.coe_le_coe.mp hadv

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
    dsimp only [dyVrfCoreMid, dyVrfCoreGame]
    simp only [hnobad, ↓reduceIte]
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
      simp only [hres, Bool.false_eq_true, ↓reduceIte]
      change (match dyWordEvalWithProof P d
            ((if δ₀ = 0 then (1 : ZMod q) else δ₀).val, s.val)
            (P.G₀.encode d ((if δ₀ = 0 then (1 : ZMod q) else δ₀) • P.G₀.generator d),
              P.G₁.encode d (s • P.G₁.generator d)) res.1.1 with
          | none => PMF.pure false
          | some (yStarWord, _) => _) = _
      rw [hev]
      dsimp only [Params.evalWithProof]
      simp only [hne, ↓reduceIte, Option.map_some]
  refine (uniform_zmod_agree_le bad _ _ hagree).trans ?_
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
    ext b; simp only [PMF.bind_apply]
    refine tsum_congr fun δRaw => ?_
    by_cases hδ : δRaw ∈ (ProbComp.eval (P.G₀.sampleExp n d)).support
    · congr 1
      refine tsum_congr fun sRaw => ?_
      by_cases hs : sRaw ∈ (ProbComp.eval (P.G₀.sampleExp n d)).support
      · have hδlt : δRaw < q := sampleExp_lt_order P n d hδ
        have hslt : sRaw < q := sampleExp_lt_order P n d hs
        simp [hδlt, hslt]
      · simp only [PMF.mem_support_iff, not_not] at hs; simp [hs]
    · simp only [PMF.mem_support_iff, not_not] at hδ; simp [hδ]
  have h1 : Game.advantage lhs unifMid ≤ 2 / 2 ^ n := by
    dsimp only [lhs, unifMid]
    rw [dyVrfInner_eq_sampleExp_mid, heq2]
    exact P.G₀.advantage_bind_sampleExp_pair_le n d (dyVrfCoreMid P B A n d isReal)
  exact (Game.advantage_triangle lhs unifMid _).trans
    (add_le_add h1 (dyVrfMid_core_advantage_le P B A n d isReal))

private lemma shiftedLinearPoly_const_ne_zero {q : ℕ} [Fact q.Prime] {bound xGuess : ℕ}
    (hbound : bound ≤ q) (hx : xGuess < bound) :
    (((shiftedLinearPoly q bound xGuess none).headD 0 : ℕ) : ZMod q) ≠ 0 := by
  have hev := evalCoeffList_shiftedLinearPoly_none bound xGuess 0 (q := q)
  rw [evalCoeffList_headD_add_tail, zero_mul, add_zero] at hev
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
  if !(B n ≤ q) || decide (δ = 0) ||
      decide (∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0) then
    PMF.pure false
  else
    let pkWord := (P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d))
    let inWord := encProd P.G₀.encDesc (encProd encBits encBits) (d, pkWord)
    (ProbComp.eval ((ProbOracleComp.runState (A.choose n inWord)
      (dyVrfOracle P B n d (δ.val, s.val) pkWord)).run [])).bind fun res =>
      if !(res.1.1 < B n) || decide (res.1.1 ∈ res.2) then
        PMF.pure false
      else if isReal then
        let yStar := (dyParams P d (δ • P.G₀.generator d)).eval s (res.1.1 : ZMod q)
        ProbComp.eval (A.guess n (P.GT.encode d yStar, res.1.2))
      else
        (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d), res.1.2))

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
  · refine (uniform_zmod_agree_le {0} _ _ ?_).trans ?_
    · intro δ hδ
      simp only [Finset.mem_singleton] at hδ
      congr 1; funext s
      dsimp only [dyVrfCoreGame, dyVrfCoreUnif, q]
      simp [show B n ≤ P.G₀.order d from hBq, hδ]
    · simp only [Finset.card_singleton, Nat.cast_one]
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
  if !(B n ≤ q) || decide (δ = 0) ||
      decide (∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0) then
    PMF.pure false
  else
    let pkWord := (P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d))
    let inWord := encProd P.G₀.encDesc (encProd encBits encBits) (d, pkWord)
    (ProbComp.eval ((ProbOracleComp.runState (A.choose n inWord)
      (dyVrfOracle P B n d (δ.val, s.val) pkWord)).run [])).bind fun res =>
      if !(res.1.1 < B n) || decide (res.1.1 ∈ res.2) || !(res.1.1 == xGuess) then
        PMF.pure false
      else if isReal then
        let yStar := (dyParams P d (δ • P.G₀.generator d)).eval s (res.1.1 : ZMod q)
        ProbComp.eval (A.guess n (P.GT.encode d yStar, res.1.2))
      else
        (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d), res.1.2))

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
        (({0} : Finset (ZMod q)).card : ℝ≥0) / q :=
    uniform_zmod_agree_le {0} _ _ fun r₀ hr₀ => by
      simp only [Finset.mem_singleton] at hr₀
      simp [hr₀]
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
  · rintro (⟨j, hj, hzero⟩ | hzero)
    · exact ⟨j.val, Finset.mem_range.mpr j.isLt, by simpa [add_assoc] using hzero⟩
    · exact ⟨xGuess, Finset.mem_range.mpr hx, hzero⟩
  · rintro ⟨j, hj, hzero⟩
    rw [Finset.mem_range] at hj
    by_cases hjeq : j = xGuess
    · exact Or.inr (hjeq ▸ hzero)
    · refine Or.inl ⟨⟨j, hj⟩, by simp [hjeq], ?_⟩
      simpa [add_assoc] using hzero

private lemma natCast_neg_mod {q : ℕ} [NeZero q] (x : ℕ) :
    (((q - x % q) % q : ℕ) : ZMod q) = -(x : ZMod q) := by
  have hle : x % q ≤ q := (Nat.mod_lt x (NeZero.pos q)).le
  have hadd : q - x % q + x % q = q := Nat.sub_add_cancel hle
  have hcast := congrArg (Nat.cast : ℕ → ZMod q) hadd
  simp only [Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self] at hcast
  rw [ZMod.natCast_mod]
  exact eq_neg_of_add_eq_zero_left hcast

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
  have hevalP : evalPowers₀ P d (shiftedLinearPoly q (B n) xGuess (some (min (B n) xq)))
      powersWords =
      P.G₀.encode d ((Polynomial.evalCoeffList α
        ((shiftedLinearPoly q (B n) xGuess (some xq)).map Nat.cast)) • P.G₀.generator d) := by
    rw [hmin]
    exact evalPowers₀_ofFn P d α (degree n + 1) _ (hmin ▸ hlen)
  have hqα : (s + (xq : ZMod q)) *
      Polynomial.evalCoeffList α ((shiftedLinearPoly q (B n) xGuess (some xq)).map Nat.cast) =
      fα := by
    simpa [α, add_assoc] using evalCoeffList_shiftedLinearPoly_some (q := q) hxq hne α
  have hinv : Polynomial.evalCoeffList α
      ((shiftedLinearPoly q (B n) xGuess (some xq)).map Nat.cast) = fα * (s + (xq : ZMod q))⁻¹ :=
    eq_mul_inv_iff_mul_eq₀ hne0 |>.mpr (by rw [mul_comm, hqα])
  have hpi : P.G₀.smul (d, r, evalPowers₀ P d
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
  let q := P.G₀.order d
  let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
  let powersWords := powers₀.map (P.G₀.encode d)
  let fCoeffs := shiftedLinearPoly q (B n) xGuess none
  let g₀Raw := evalPowers₀ P d fCoeffs powersWords
  let u₁Word := P.G₁.encode d (α • P.G₁.generator d)
  if g₀Raw == P.G₀.encode d 0 || u₁Word == P.G₁.encode d 0 then
    PMF.pure false
  else
    let g₁Word := P.G₁.encode d (P.G₁.generator d)
    let g₀'Word := P.G₀.smul (d, r, g₀Raw)
    let pk₁Word := P.G₁.add (d, u₁Word, P.G₁.smul (d, (q - xGuess % q) % q, g₁Word))
    let inWord := encProd P.G₀.encDesc (encProd encBits encBits) (d, (g₀'Word, pk₁Word))
    (ProbComp.eval ((ProbOracleComp.runState (A.choose n inWord)
      (dyVrfSimOracle P B n d xGuess r powersWords)).run false)).bind fun res =>
      if res.2 || !(res.1.1 < B n) || !(res.1.1 == xGuess) then
        PMF.pure false
      else
        let f₀ := fCoeffs.headD 0
        let gCoeffs := fCoeffs.tail
        let pairGWord := P.pairEncoded (d, evalPowers₀ P d gCoeffs powersWords, g₁Word)
        let zWord := P.GT.encode d
          (if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d)
        let yStarWord := P.GT.add (d, P.GT.smul (d, (r * f₀) % q, zWord),
          P.GT.smul (d, r, pairGWord))
        ProbComp.eval (A.guess n (yStarWord, res.1.2))

private lemma qDbdhiCore_challenge_real (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (n : ℕ) (d : P.G₀.Desc) (hdeg : B n ≤ degree n) {xGuess r : ℕ}
    (s : ZMod (P.G₀.order d)) (hα0 : s + (xGuess : ZMod (P.G₀.order d)) ≠ 0) :
    let q := P.G₀.order d
    let α := s + (xGuess : ZMod q)
    let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
    let powersWords := powers₀.map (P.G₀.encode d)
    let fCoeffs := shiftedLinearPoly q (B n) xGuess none
    let fα := Polynomial.evalCoeffList α (fCoeffs.map Nat.cast)
    let δ : ZMod q := (r : ZMod q) * fα
    let pairGWord := P.pairEncoded (d, evalPowers₀ P d fCoeffs.tail powersWords,
      P.G₁.encode d (P.G₁.generator d))
    P.GT.add (d, P.GT.smul (d, (r * fCoeffs.headD 0) % q,
        P.GT.encode d (α⁻¹ • P.GT.generator d)),
      P.GT.smul (d, r, pairGWord)) =
      P.GT.encode d ((dyParams P d (δ • P.G₀.generator d)).eval s (xGuess : ZMod q)) := by
  intro q α powers₀ powersWords fCoeffs fα δ pairGWord
  have hlen : fCoeffs.tail.length ≤ degree n + 1 := by
    rw [List.length_tail]
    exact (Nat.sub_le _ 1).trans ((length_shiftedLinearPoly_le q (B n) xGuess none).trans
      (Nat.succ_le_succ hdeg))
  have hg : evalPowers₀ P d fCoeffs.tail powersWords =
      P.G₀.encode d ((Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast)) •
        P.G₀.generator d) :=
    evalPowers₀_ofFn P d α (degree n + 1) fCoeffs.tail hlen
  have hpair : pairGWord =
      P.GT.encode d ((Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast)) •
        P.GT.generator d) := by
    dsimp only [pairGWord]
    rw [hg, P.pairEncoded_encode, LinearMap.map_smul, LinearMap.smul_apply, P.pair_generator]
  rw [hpair, P.GT.smul_encode, P.GT.smul_encode, P.GT.add_encode, smul_smul, smul_smul,
    ← add_smul]
  dsimp only [dyParams, Params.eval, Params.target]
  rw [LinearMap.map_smul, LinearMap.smul_apply, P.pair_generator, smul_smul]
  congr 2
  rw [ZMod.natCast_mod, Nat.cast_mul, mul_assoc, ← mul_add]
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hα0' : α ≠ 0 := hα0
  have hhead : (fCoeffs.headD 0 : ZMod q) * α⁻¹ +
      Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast) = fα * α⁻¹ := by
    have hs := evalCoeffList_headD_add_tail fCoeffs α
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
    let powersWords := powers₀.map (P.G₀.encode d)
    let fCoeffs := shiftedLinearPoly q (B n) xGuess none
    let pairGWord := P.pairEncoded (d, evalPowers₀ P d fCoeffs.tail powersWords,
      P.G₁.encode d (P.G₁.generator d))
    (PMF.uniformOfFintype (ZMod q)).bind (fun β =>
      let yStarWord := P.GT.add (d, P.GT.smul (d, (r * fCoeffs.headD 0) % q,
          P.GT.encode d (β • P.GT.generator d)), P.GT.smul (d, r, pairGWord))
      ProbComp.eval (A.guess n (yStarWord, stateWord))) =
    (PMF.uniformOfFintype (ZMod q)).bind fun β =>
      ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d), stateWord)) := by
  intro q powers₀ powersWords fCoeffs pairGWord
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hlen : fCoeffs.tail.length ≤ degree n + 1 := by
    rw [List.length_tail]
    exact (Nat.sub_le _ 1).trans ((length_shiftedLinearPoly_le q (B n) xGuess none).trans
      (Nat.succ_le_succ hdeg))
  have hg : evalPowers₀ P d fCoeffs.tail powersWords =
      P.G₀.encode d ((Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast)) •
        P.G₀.generator d) :=
    evalPowers₀_ofFn P d α (degree n + 1) fCoeffs.tail hlen
  have hpair : pairGWord =
      P.GT.encode d ((Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast)) •
        P.GT.generator d) := by
    dsimp only [pairGWord]
    rw [hg, P.pairEncoded_encode, LinearMap.map_smul, LinearMap.smul_apply, P.pair_generator]
  have hf0 : ((fCoeffs.headD 0 : ℕ) : ZMod q) ≠ 0 := shiftedLinearPoly_const_ne_zero hBq hx
  have hcoeff : ((r * fCoeffs.headD 0 : ℕ) : ZMod q) ≠ 0 := by
    rw [Nat.cast_mul]; exact mul_ne_zero hr0 hf0
  let e : Equiv.Perm (ZMod q) := (Equiv.mulLeft₀ _ hcoeff).trans
    (Equiv.addRight ((r : ZMod q) * Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast)))
  have heq :
      ((PMF.uniformOfFintype (ZMod q)).bind fun β =>
        ProbComp.eval (A.guess n (P.GT.add (d, P.GT.smul (d, (r * fCoeffs.headD 0) % q,
            P.GT.encode d (β • P.GT.generator d)), P.GT.smul (d, r, pairGWord)), stateWord))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun β =>
        ProbComp.eval (A.guess n (P.GT.encode d ((e β) • P.GT.generator d), stateWord)) := by
    congr 1; funext β
    dsimp only [e, Equiv.coe_trans, Function.comp_apply, Equiv.mulLeft₀_apply]
    change ProbComp.eval (A.guess n (P.GT.add (d, P.GT.smul (d, (r * fCoeffs.headD 0) % q,
        P.GT.encode d (β • P.GT.generator d)), P.GT.smul (d, r, pairGWord)), stateWord)) =
      ProbComp.eval (A.guess n (P.GT.encode d
        ((((r * fCoeffs.headD 0 : ℕ) : ZMod q) * β +
          (r : ZMod q) * Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast)) •
        P.GT.generator d), stateWord))
    rw [hpair, P.GT.smul_encode, P.GT.smul_encode, P.GT.add_encode, smul_smul, smul_smul,
      ← add_smul, ZMod.natCast_mod]
  rw [heq]
  exact Cslib.Probability.PMF.uniformOfFintype_bind_equiv e
    (fun β => ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d), stateWord)))

private lemma qDbdhiCore_postChoose_eq (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (hBq : B n ≤ P.G₀.order d) (hdeg : B n ≤ degree n) {xGuess r : ℕ} (hx : xGuess < B n)
    (hr0 : (r : ZMod (P.G₀.order d)) ≠ 0) (s : ZMod (P.G₀.order d))
    (hα0 : s + (xGuess : ZMod (P.G₀.order d)) ≠ 0)
    (res : (ℕ × List Bool) × List ℕ) :
    let q := P.G₀.order d
    let α := s + (xGuess : ZMod q)
    let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
    let powersWords := powers₀.map (P.G₀.encode d)
    let fCoeffs := shiftedLinearPoly q (B n) xGuess none
    let fα := Polynomial.evalCoeffList α (fCoeffs.map Nat.cast)
    let δ : ZMod q := (r : ZMod q) * fα
    (if decide (xGuess ∈ res.2) || !(res.1.1 < B n) || !(res.1.1 == xGuess) then PMF.pure false
     else (PMF.uniformOfFintype (ZMod q)).bind fun β =>
       let pairGWord := P.pairEncoded (d, evalPowers₀ P d fCoeffs.tail powersWords,
         P.G₁.encode d (P.G₁.generator d))
       let zWord := P.GT.encode d
         (if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d)
       let yStarWord := P.GT.add (d, P.GT.smul (d, (r * fCoeffs.headD 0) % q, zWord),
         P.GT.smul (d, r, pairGWord))
       ProbComp.eval (A.guess n (yStarWord, res.1.2))) =
    (if !(res.1.1 < B n) || decide (res.1.1 ∈ res.2) || !(res.1.1 == xGuess) then
      PMF.pure false
    else if isReal then
      let yStar := (dyParams P d (δ • P.G₀.generator d)).eval s (res.1.1 : ZMod q)
      ProbComp.eval (A.guess n (P.GT.encode d yStar, res.1.2))
    else
      (PMF.uniformOfFintype (ZMod q)).bind fun β =>
        ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d), res.1.2))) := by
  intro q α powers₀ powersWords fCoeffs fα δ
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
    let powersWords := (List.ofFn fun i : Fin (degree n + 1) =>
      (α ^ i.val) • P.G₀.generator d).map (P.G₀.encode d)
    (evalPowers₀ P d (shiftedLinearPoly q (B n) xGuess none) powersWords == P.G₀.encode d 0 ||
      P.G₁.encode d (α • P.G₁.generator d) == P.G₁.encode d 0) =
      decide (∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0) := by
  intro q α powersWords
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hflen : (shiftedLinearPoly q (B n) xGuess none).length ≤ degree n + 1 :=
    (length_shiftedLinearPoly_le q (B n) xGuess none).trans (Nat.succ_le_succ hdeg)
  rw [evalPowers₀_ofFn P d α (degree n + 1) _ hflen, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, (P.G₀.encode_injective d).eq_iff,
    (P.G₁.encode_injective d).eq_iff, smul_eq_zero, P.G₀.generator_ne_zero d,
    P.G₁.generator_ne_zero d, or_false, decide_eq_true_eq]
  exact shiftedLinearPoly_bad_iff hx s

private lemma qDbdhiCore_bind_beta_swap (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (hdeg : B n ≤ degree n) {xGuess : ℕ} (hx : xGuess < B n)
    (s : ZMod (P.G₀.order d)) (r : ℕ)
    (hnobad : ¬ ∃ j ∈ Finset.range (P.G₀.order d |> fun _ => B n),
      s + (j : ZMod (P.G₀.order d)) = 0) :
    let q := P.G₀.order d
    let α := s + (xGuess : ZMod q)
    let fα := Polynomial.evalCoeffList α ((shiftedLinearPoly q (B n) xGuess none).map Nat.cast)
    let δ : ZMod q := (r : ZMod q) * fα
    let powersWords := (List.ofFn fun i : Fin (degree n + 1) =>
      (α ^ i.val) • P.G₀.generator d).map (P.G₀.encode d)
    let inWord := encProd P.G₀.encDesc (encProd encBits encBits)
      (d, (P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d)))
    (PMF.uniformOfFintype (ZMod q)).bind (fun β =>
      qDbdhiCore P degree B A n d isReal xGuess r α β) =
      (ProbComp.eval ((ProbOracleComp.runState (A.choose n inWord)
        (dyVrfSimOracle P B n d xGuess r powersWords)).run false)).bind fun res =>
        if res.2 || !(res.1.1 < B n) || !(res.1.1 == xGuess) then PMF.pure false
        else (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          let fCoeffs := shiftedLinearPoly q (B n) xGuess none
          let pairGWord := P.pairEncoded (d, evalPowers₀ P d fCoeffs.tail powersWords,
            P.G₁.encode d (P.G₁.generator d))
          let zWord := P.GT.encode d
            (if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d)
          let yStarWord := P.GT.add (d, P.GT.smul (d, (r * fCoeffs.headD 0) % q, zWord),
            P.GT.smul (d, r, pairGWord))
          ProbComp.eval (A.guess n (yStarWord, res.1.2)) := by
  intro q α fα δ powersWords inWord
  have hflen : (shiftedLinearPoly q (B n) xGuess none).length ≤ degree n + 1 :=
    (length_shiftedLinearPoly_le q (B n) xGuess none).trans (Nat.succ_le_succ hdeg)
  have hg₀' : P.G₀.smul (d, r, evalPowers₀ P d (shiftedLinearPoly q (B n) xGuess none)
      powersWords) = P.G₀.encode d (δ • P.G₀.generator d) := by
    rw [evalPowers₀_ofFn P d α (degree n + 1) _ hflen, P.G₀.smul_encode, smul_smul]
  have hpk₁ : P.G₁.add (d, P.G₁.encode d (α • P.G₁.generator d),
      P.G₁.smul (d, (q - xGuess % q) % q, P.G₁.encode d (P.G₁.generator d))) =
      P.G₁.encode d (s • P.G₁.generator d) := by
    rw [P.G₁.smul_encode, P.G₁.add_encode, natCast_neg_mod, ← add_smul]; simp [α]
  have hL : ∀ β, qDbdhiCore P degree B A n d isReal xGuess r α β =
      (ProbComp.eval ((ProbOracleComp.runState (A.choose n inWord)
        (dyVrfSimOracle P B n d xGuess r powersWords)).run false)).bind fun res =>
        if res.2 || !(res.1.1 < B n) || !(res.1.1 == xGuess) then PMF.pure false
        else
          let fCoeffs := shiftedLinearPoly q (B n) xGuess none
          let pairGWord := P.pairEncoded (d, evalPowers₀ P d fCoeffs.tail powersWords,
            P.G₁.encode d (P.G₁.generator d))
          let zWord := P.GT.encode d
            (if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d)
          let yStarWord := P.GT.add (d, P.GT.smul (d, (r * fCoeffs.headD 0) % q, zWord),
            P.GT.smul (d, r, pairGWord))
          ProbComp.eval (A.guess n (yStarWord, res.1.2)) := by
    intro β; dsimp only [qDbdhiCore]
    rw [qDbdhiCore_guard_eq P n d hdeg hx s, decide_eq_false hnobad]
    simp only [Bool.false_eq_true, reduceIte]
    dsimp only [q, α, fα, δ, powersWords] at hg₀' hpk₁
    rw [hg₀', hpk₁]
  simp_rw [hL]
  rw [PMF.bind_comm]
  congr 1; funext res
  by_cases hb : res.2 || !(res.1.1 < B n) || !(res.1.1 == xGuess) <;>
    simp [hb, PMF.bind_const]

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
  have hrz : (r : ZMod q) ≠ 0 := by
    have hrpos : 0 < r := by dsimp only [r]; split_ifs <;> omega
    have hrlt : r < q := by
      dsimp only [r]; split_ifs
      · exact (P.G₀.prime_order d).one_lt
      · exact ZMod.val_lt r₀
    intro hz; rw [ZMod.natCast_eq_zero_iff] at hz
    exact hrpos.ne' (Nat.eq_zero_of_dvd_of_lt hz hrlt)
  by_cases hbad : ∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0
  · have hbody : ∀ β, qDbdhiCore P degree B A n d isReal xGuess r α β = PMF.pure false := by
      intro β; dsimp only [qDbdhiCore]
      rw [qDbdhiCore_guard_eq P n d hdeg hx s, decide_eq_true hbad]; rfl
    simp_rw [hbody]; rw [PMF.bind_const]
    dsimp only [dyVrfCoreUnifAtGuess]
    simp only [decide_eq_true hbad, Bool.or_true, reduceIte]
  · have hnobad_α : α ≠ 0 := fun h => hbad ⟨xGuess, Finset.mem_range.mpr hx, h⟩
    have hnobad_f : fα ≠ 0 := fun h => hbad ((shiftedLinearPoly_bad_iff hx s).mp (Or.inl h))
    have hδ0 : δ ≠ 0 := mul_ne_zero hrz hnobad_f
    let powersWords := (List.ofFn fun i : Fin (degree n + 1) =>
      (α ^ i.val) • P.G₀.generator d).map (P.G₀.encode d)
    let inWord := encProd P.G₀.encDesc (encProd encBits encBits)
      (d, (P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d)))
    rw [qDbdhiCore_bind_beta_swap P A n d isReal hdeg hx s r hbad]
    have hcondF : (!(B n ≤ P.G₀.order d) || decide (δ = 0) ||
        decide (∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0)) = false := by
      simp only [decide_eq_true (show B n ≤ P.G₀.order d from hBq), Bool.not_true,
        Bool.false_or, decide_eq_false hδ0,
        decide_eq_false (show ¬ ∃ j ∈ Finset.range (B n),
          s + (j : ZMod (P.G₀.order d)) = 0 from hbad)]
    dsimp only [dyVrfCoreUnifAtGuess]
    rw [hcondF]
    simp only [Bool.false_eq_true, reduceIte]
    have hbisim := (runState_dyVrfOracle_bisim P B n d (δ.val, s.val)
      (P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d))
      xGuess r powersWords
      (fun xq hxq hne => dyVrfSimReply_eq_wordEval P n d hdeg hx hxq hne s hbad)
      (fun res => if res.2 || !(res.1.1 < B n) || !(res.1.1 == xGuess) then PMF.pure false
        else (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          let fCoeffs := shiftedLinearPoly q (B n) xGuess none
          let pairGWord := P.pairEncoded (d, evalPowers₀ P d fCoeffs.tail powersWords,
            P.G₁.encode d (P.G₁.generator d))
          let zWord := P.GT.encode d
            (if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d)
          let yStarWord := P.GT.add (d, P.GT.smul (d, (r * fCoeffs.headD 0) % q, zWord),
            P.GT.smul (d, r, pairGWord))
          ProbComp.eval (A.guess n (yStarWord, res.1.2)))
      (fun a => by simp) (A.choose n inWord) [] false rfl).symm
    rw [hbisim]
    congr 1; funext res; dsimp only
    exact qDbdhiCore_postChoose_eq P A n d isReal hBq hdeg hx hrz s hnobad_α res

private lemma dyVrfCoreUnifAtGuess_eq_pure_false_of_bad (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (xGuess : ℕ)
    (δ s : ZMod (P.G₀.order d))
    (hbad : ∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0) :
    dyVrfCoreUnifAtGuess P B A n d isReal xGuess δ s = PMF.pure false := by
  dsimp only [dyVrfCoreUnifAtGuess]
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
  have hcommR :
      ((PMF.uniformOfFintype (ZMod q)).bind fun r₀ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)).bind fun β =>
            qDbdhiCore P degree B A n d isReal xGuess
              (if r₀.val = 0 then 1 else r₀.val) α β) =
      (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          (PMF.uniformOfFintype (ZMod q)).bind fun r₀ =>
            qDbdhiCore P degree B A n d isReal xGuess
              (if r₀.val = 0 then 1 else r₀.val) α β := by
    rw [PMF.bind_comm]; congr 1; funext α; exact PMF.bind_comm _ _ _
  rw [hcommR]
  refine Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod q)) _ _ fun α => ?_
  refine Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod q)) _ _ fun β => ?_
  have heqL :
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
        qDbdhiCore P degree B A n d isReal xGuess (if rRaw = 0 then 1 else rRaw) α β) =
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
        qDbdhiCore P degree B A n d isReal xGuess
          (if (rRaw : ZMod q).val = 0 then 1 else (rRaw : ZMod q).val) α β := by
    ext b; simp only [PMF.bind_apply]
    refine tsum_congr fun rRaw => ?_
    by_cases hr : rRaw ∈ (ProbComp.eval (P.G₀.sampleExp n d)).support
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (sampleExp_lt_order P n d hr)]
    · simp only [PMF.mem_support_iff, not_not] at hr; simp [hr]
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
  · dsimp only [dyVrfCoreUnif]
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
    simp [dyVrfCoreUnif, hnot]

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
        dsimp only [dyVrfCoreUnifAtGuess]
        by_cases hi : i.val < B n
        · simp only [hi, decide_true, Bool.not_true, Bool.false_eq_true, reduceIte]
          rw [houter']; simp only [reduceIte]
        · simp only [hi, decide_false, Bool.not_false, reduceIte]
      rw [hL]
      dsimp only [dyVrfCoreUnif]
      rw [houter']; simp
    · have houter' : (!(B n ≤ P.G₀.order d) || decide (δ = 0) ||
          decide (∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0)) = false := by
        simpa [q] using houter
      dsimp only [dyVrfCoreUnifAtGuess, dyVrfCoreUnif]
      simp only [houter', Bool.false_eq_true, reduceIte]
      exact dyVrfGuess_sum_fin_eq (B n) (dyadicSize (B n - 1)) hBM _ _
  · have hcf : (0 < B n && B n ≤ P.G₀.order d) = false := by
      rw [Bool.and_eq_false_iff]; simpa [decide_eq_false_iff_not] using not_and_or.mp hcond
    rw [dyVrfCoreUnifDesc_eq_pure_false P B A n d isReal hcond]
    dsimp only [dyVrfGuessDesc]
    simp [hcf]

private lemma eval_ite (c : Prop) [Decidable c] (a b : ProbComp Bool) :
    ProbComp.eval (if c then a else b) = if c then ProbComp.eval a else ProbComp.eval b := by
  split_ifs <;> rfl

private lemma qDbdhiRealGame_eq_bind_qDbdhiAtDesc (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary) (n : ℕ) :
    P.qDbdhiRealGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n =
      (setup n).bind fun d => qDbdhiAtDesc P degree B A n d true := by
  dsimp only [qDbdhiRealGame, dyVrfToQDBDHIDistinguisher, qDbdhiAtDesc, qDbdhiCore]
  congr 1; funext d; congr 1; funext α
  refine (PMF.bind_const (PMF.uniformOfFintype (ZMod (P.G₀.order d))) _).symm.trans ?_
  congr 1; funext β
  simp only [eval_ite, ProbComp.eval_bind, ProbComp.eval_pure, reduceIte]

private lemma qDbdhiRandomGame_eq_bind_qDbdhiAtDesc (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary) (n : ℕ) :
    P.qDbdhiRandomGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n =
      (setup n).bind fun d => qDbdhiAtDesc P degree B A n d false := by
  dsimp only [qDbdhiRandomGame, dyVrfToQDBDHIDistinguisher, qDbdhiAtDesc, qDbdhiCore]
  congr 1; funext d; congr 1; funext α; congr 1; funext β
  simp only [eval_ite, ProbComp.eval_bind, ProbComp.eval_pure, Bool.false_eq_true, reduceIte]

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

/-- Explicit single-parameter security bound reducing the distinguishing advantage between
`dyVrfRealGame` and `dyVrfIdealGame` to the `q`-DBDHI distinguishing advantage of
`dyVrfToQDBDHIDistinguisher P B A`, plus statistical/order error terms. -/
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
    (A : VRFAdversary) (n : ℕ) (d : P.G₀.Desc) (hpos : 0 < B n) {ε : ℝ≥0}
    (hord : (P.G₀.order d : ℝ≥0)⁻¹ ≤ ε) (isReal : Bool) :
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
      (dyVrfCoreUnifDesc P B A n d isReal) ≤ 2 / 2 ^ n + 2 * (B n : ℝ≥0) * ε := by
  let mid : Game := (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ₀ =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
      dyVrfCoreGame P B A n d isReal δ₀ s
  refine (Game.advantage_triangle _ mid _).trans ?_
  have h1 := dyVrfInner_core_advantage_le P B A n d isReal
  have h2 := dyVrfCore_unif_advantage_le P B A n d isReal hpos
  have hord' : (B n : ℝ≥0) / P.G₀.order d ≤ (B n : ℝ≥0) * ε := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hord zero_le
  calc _ ≤ (2 / 2 ^ n + (B n : ℝ≥0) / P.G₀.order d) + (B n : ℝ≥0) / P.G₀.order d :=
        add_le_add h1 h2
    _ ≤ (2 / 2 ^ n + (B n : ℝ≥0) * ε) + (B n : ℝ≥0) * ε :=
        add_le_add (add_le_add le_rfl hord') hord'
    _ = 2 / 2 ^ n + 2 * (B n : ℝ≥0) * ε := by ring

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
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary) (n : ℕ) (hpos : 0 < B n)
    {ε : ℝ≥0} (horder : ∀ d ∈ (setup n).support, (P.G₀.order d : ℝ≥0)⁻¹ ≤ ε) (isReal : Bool) :
    Game.advantage
      (if isReal then dyVrfRealGame P B setup A n else dyVrfIdealGame P B setup A n)
      ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d isReal) ≤
      2 / 2 ^ n + 2 * (B n : ℝ≥0) * ε := by
  cases isReal
  · simp only [Bool.false_eq_true, reduceIte]
    rw [dyVrfIdealGame_eq_realForm]
    exact Game.advantage_bind_le_of_support (setup n) _ _ fun d hd =>
      dyVrfInner_coreUnif_per_desc P B A n d hpos (horder d hd) false
  · simp only [reduceIte]
    exact Game.advantage_bind_le_of_support (setup n) _ _ fun d hd =>
      dyVrfInner_coreUnif_per_desc P B A n d hpos (horder d hd) true

private lemma dyVrfGuess_advantage_le (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary) (n : ℕ)
    (hdeg : B n ≤ degree n) {ε : ℝ≥0}
    (horder : ∀ d ∈ (setup n).support, (P.G₀.order d : ℝ≥0)⁻¹ ≤ ε) :
    Game.advantage
      ((setup n).bind fun d => dyVrfGuessDesc P B A n d true)
      ((setup n).bind fun d => dyVrfGuessDesc P B A n d false) ≤
      2 / 2 ^ n + 2 * ε +
        Game.advantage
          (P.qDbdhiRealGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)
          (P.qDbdhiRandomGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n) := by
  have hG : ∀ isReal,
      Game.advantage
        ((setup n).bind fun d => dyVrfGuessDesc P B A n d isReal)
        ((setup n).bind fun d => qDbdhiAtDesc P degree B A n d isReal) ≤
        1 / 2 ^ n + ε := fun isReal =>
    Game.advantage_bind_le_of_support (setup n) _ _ fun d hd =>
      (dyVrfGuessDesc_qDbdhiAtDesc_advantage_le P degree B A n d isReal hdeg).trans
        (add_le_add le_rfl (horder d hd))
  rw [qDbdhiRealGame_eq_bind_qDbdhiAtDesc, qDbdhiRandomGame_eq_bind_qDbdhiAtDesc]
  refine (Game.advantage_triangle _
    ((setup n).bind fun d => qDbdhiAtDesc P degree B A n d true) _).trans ?_
  refine (add_le_add (hG true) ((Game.advantage_triangle _
    ((setup n).bind fun d => qDbdhiAtDesc P degree B A n d false) _).trans
    (add_le_add le_rfl ((Game.advantage_comm _ _).trans_le (hG false))))).trans ?_
  refine le_of_eq ?_
  ring

/-- Explicit single-parameter security bound reducing the distinguishing advantage between
`dyVrfRealGame` and `dyVrfIdealGame` to the `q`-DBDHI distinguishing advantage of
`dyVrfToQDBDHIDistinguisher P B A`, plus statistical/order error terms. -/
theorem dyVrf_advantage_le (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary) (n : ℕ)
    (hdeg : B n ≤ degree n) {ε : ℝ≥0}
    (horder : ∀ d ∈ (setup n).support, (P.G₀.order d : ℝ≥0)⁻¹ ≤ ε) :
    Game.advantage (dyVrfRealGame P B setup A n) (dyVrfIdealGame P B setup A n) ≤
      4 / 2 ^ n + 4 * (B n : ℝ≥0) * ε +
        (dyadicSize (B n - 1) : ℝ≥0) *
          (2 / 2 ^ n + 2 * ε +
            Game.advantage
              (P.qDbdhiRealGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)
              (P.qDbdhiRandomGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)) := by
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
          2 / 2 ^ n + 2 * (B n : ℝ≥0) * ε := by
      simpa using dyVrfGame_coreUnif_advantage_le P B setup A n hpos horder true
    have hIle :
        Game.advantage ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d false)
          (dyVrfIdealGame P B setup A n) ≤ 2 / 2 ^ n + 2 * (B n : ℝ≥0) * ε := by
      rw [Game.advantage_comm]
      simpa using dyVrfGame_coreUnif_advantage_le P B setup A n hpos horder false
    have hH := dyVrfGuess_advantage_le P setup A n hdeg horder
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
      _ ≤ (2 / 2 ^ n + 2 * (B n : ℝ≥0) * ε) +
          ((dyadicSize (B n - 1) : ℝ≥0) *
            (2 / 2 ^ n + 2 * ε +
              Game.advantage
                (P.qDbdhiRealGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)
                (P.qDbdhiRandomGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)) +
            (2 / 2 ^ n + 2 * (B n : ℝ≥0) * ε)) := by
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

/-- Adaptive pseudorandomness of the word-level Dodis–Yampolskiy VRF on `{0, ..., B n - 1}`
under `PairingGroupFamily.QDBDHI` when `B` is computable in polynomial time in unary,
`B n ≤ degree n` eventually, and `(P.G₀.order d : ℝ≥0)⁻¹` is uniformly bounded on
`(setup n).support` by a negligible function. -/
theorem QDBDHI.dyVrfSecure (P : PairingGroupFamily)
    {B degree : ℕ → ℕ} {setup : ℕ → PMF P.G₀.Desc}
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hdeg : ∀ᶠ n in Filter.atTop, B n ≤ degree n)
    (horder : ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, (P.G₀.order d : ℝ≥0)⁻¹ ≤ ε n)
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
  obtain ⟨ε, hε, hord_ev⟩ := horder
  intro A hA
  let advQ : ℕ → ℝ≥0 := fun n =>
    Game.advantage
      (P.qDbdhiRealGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)
      (P.qDbdhiRandomGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)
  have hadvQ : Negligible advQ := hQDBDHI _ (dyVrfToQDBDHIDistinguisher_isPPT P hB hA)
  have h2pow : Negligible fun n => (1 : ℝ≥0) / 2 ^ n := negligible_one_div_two_pow
  have hneg : Negligible fun n =>
      4 / 2 ^ n + 4 * (B n : ℝ≥0) * ε n +
        (dyadicSize (B n - 1) : ℝ≥0) * (2 / 2 ^ n + 2 * ε n + advQ n) := by
    have h4 : Negligible fun n => (4 : ℝ≥0) / 2 ^ n := by
      simpa [div_eq_mul_inv] using h2pow.const_mul 4
    have h2 : Negligible fun n => (2 : ℝ≥0) / 2 ^ n := by
      simpa [div_eq_mul_inv] using h2pow.const_mul 2
    have hBε : Negligible fun n => 4 * (B n : ℝ≥0) * ε n := by
      have h4B : PolynomiallyBounded fun n => 4 * B n :=
        PolynomiallyBounded.of_forall_le (4 * c) k fun n => by
          have := hB_le n; nlinarith
      simpa [mul_assoc, Nat.cast_mul] using hε.polynomiallyBounded_mul h4B
    have hinner : Negligible fun n => 2 / 2 ^ n + 2 * ε n + advQ n :=
      (h2.add (hε.const_mul 2)).add hadvQ
    exact (h4.add hBε).add (hinner.polynomiallyBounded_mul hdyadic)
  refine negligible_of_eventually_le hneg ?_
  filter_upwards [hdeg, hord_ev] with n hdegn hordn
  exact dyVrf_advantage_le P setup A n hdegn hordn

end Cslib.Crypto.PairingGroupFamily
