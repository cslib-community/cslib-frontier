/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ExplicitBounds
public import CslibFrontier.Crypto.Computational.Encryption.LoRCPA
public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Probabilistic.Time.Capture
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Generic concrete single-challenge and adaptive LoR timing reductions

Provides shared concrete halting-time bounds for:

* `Encryption.wordDistinguisher`: generic single-challenge distinguishing reduction parameterized by
  key/ciphertext extractors (`pkOf`, `ctOf`), admissibility guard `valid`, and optional fixed
  challenge bit `fixedBit`. Covers `Encryption.keyDistinguisherOn` (`fixedBit = none`),
  Regev / dual-Regev LWE distinguishers, and fixed-bit ML-KEM hybrids (`fixedBit = some b`).
* `Encryption.exists_computesInTime_wordDistinguisher`: explicit halting-time bound for
  `Encryption.wordDistinguisher`.
* `Encryption.exists_computesInTime_lorKeyDistinguisherConst`: explicit halting-time bound for
  `Encryption.lorKeyDistinguisher` with constant query count `q`.

**Warning (`#5285`, `#11120`)**: `ComputesInTime` bounds execution steps without bounding
finite-control size (`states` / `tapes`), so per-parameter concrete time reductions do not by
themselves imply uniform `IsPPT` security unless combined with an explicit description-size bound.
-/

public section

namespace Cslib.Crypto.Encryption

open Cslib Probability BitString Turing.MultiTapeTM

/-- Generic single-challenge distinguishing reduction over message type `Msg`: derive `pk` from
`(security, word)`, run `adversary.choose security pk`, check `valid security pk msg₀ msg₁`,
and either draw `bit ← ProbComp.uniform Bool` and return `guess ^^ bit` (`fixedBit = none`) or
fix `bit` (`fixedBit = some bit`) and return `guess`, defaulting to `false ^^ bit` or `false` on
inadmissible pairs. -/
@[expose] noncomputable def wordDistinguisher {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (pkOf : ℕ → List Bool → List Bool)
    (ctOf : ℕ → List Bool → List Bool → Msg → ProbComp (List Bool))
    (fixedBit : Option Bool) (adversary : AdversaryOf Msg) : Distinguisher :=
  fun security word => do
    let pk := pkOf security word
    let choice ← adversary.choose security pk
    match fixedBit with
    | none =>
      let bit ← ProbComp.uniform Bool
      if valid security pk (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
        let ciphertext ← ctOf security word pk
          (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice)
        let guess ← adversary.guess security (ChoiceOut.state choice) ciphertext
        return guess ^^ bit
      else
        return false ^^ bit
    | some bit =>
      if valid security pk (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
        let ciphertext ← ctOf security word pk
          (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice)
        adversary.guess security (ChoiceOut.state choice) ciphertext
      else
        pure false

/-- `wordDistinguisher` with `pkOf = id`, `ctOf = encrypt`, and `fixedBit = none` is
definitionally `keyDistinguisherOn`. -/
theorem wordDistinguisher_keyDistinguisherOn {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) :
    wordDistinguisher valid (fun _ pk => pk) (fun security _ pk msg => encrypt security pk msg)
      none adversary = keyDistinguisherOn valid encrypt adversary :=
  rfl

section WordDistinguisher

private noncomputable def wordThen {Msg : Type} (pkOf : ℕ → List Bool → List Bool)
    (ctOf : ℕ → List Bool → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (q : ((ℕ × List Bool) × ChoiceOut Msg) × Bool) :
    ProbComp Bool := do
  let ciphertext ← ctOf q.1.1.1 q.1.1.2 (pkOf q.1.1.1 q.1.1.2)
    (if q.2 then ChoiceOut.msg₁ q.1.2 else ChoiceOut.msg₀ q.1.2)
  adversary.guess q.1.1.1 (ChoiceOut.state q.1.2) ciphertext

private noncomputable def wordGuarded {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (pkOf : ℕ → List Bool → List Bool)
    (ctOf : ℕ → List Bool → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (q : ((ℕ × List Bool) × ChoiceOut Msg) × Bool) :
    ProbComp Bool :=
  if valid q.1.1.1 (pkOf q.1.1.1 q.1.1.2) (ChoiceOut.msg₀ q.1.2) (ChoiceOut.msg₁ q.1.2) then
    wordThen pkOf ctOf adversary q
  else
    pure false

private noncomputable def wordTail {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (pkOf : ℕ → List Bool → List Bool)
    (ctOf : ℕ → List Bool → List Bool → Msg → ProbComp (List Bool))
    (fixedBit : Option Bool) (adversary : AdversaryOf Msg)
    (p : (ℕ × List Bool) × ChoiceOut Msg) : ProbComp Bool :=
  match fixedBit with
  | none => do
    let bit ← ProbComp.uniform Bool
    let guess ← wordGuarded valid pkOf ctOf adversary (p, bit)
    return guess ^^ bit
  | some bit => wordGuarded valid pkOf ctOf adversary (p, bit)

private theorem eval_wordDistinguisher {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (pkOf : ℕ → List Bool → List Bool)
    (ctOf : ℕ → List Bool → List Bool → Msg → ProbComp (List Bool))
    (fixedBit : Option Bool) (adversary : AdversaryOf Msg) (security : ℕ) (word : List Bool) :
    ProbComp.eval (wordDistinguisher valid pkOf ctOf fixedBit adversary security word) =
      ProbComp.eval (do
        let choice ← adversary.choose security (pkOf security word)
        wordTail valid pkOf ctOf fixedBit adversary ((security, word), choice)) := by
  cases fixedBit with
  | some b => rfl
  | none =>
    simp only [wordDistinguisher, wordTail, wordGuarded, wordThen, ProbComp.eval_bind]
    congr 1
    funext choice
    congr 1
    funext bit
    cases valid security (pkOf security word) (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) <;>
      simp [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.map, Function.comp_def]

private theorem computesInTimeOn_wordCt {Msg : Type} {encMsg : Msg ↪ List Bool}
    {pkOf : ℕ → List Bool → List Bool}
    {ctOf : ℕ → List Bool → List Bool → Msg → ProbComp (List Bool)}
    (hpk : ComputableInPolyTime (fun p : ℕ × List Bool => pkOf p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hct : IsPPTOn (encProd (encProd encUnary encBits) (encProd encBits encMsg)) encBits
      (fun q => ctOf q.1.1 q.1.2 q.2.1 q.2.2)) :
    ∃ C D cOut dOut : ℕ,
      (∀ q : ((ℕ × List Bool) × ChoiceOut Msg) × Bool, ∀ ct ∈
        (ProbComp.eval (ctOf q.1.1.1 q.1.1.2 (pkOf q.1.1.1 q.1.1.2)
          (if q.2 then ChoiceOut.msg₁ q.1.2 else ChoiceOut.msg₀ q.1.2))).support,
        ct.length ≤ cOut * ((encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg))
          encBool q).length + 1) ^ dOut) ∧
      ComputesInTimeOn (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool)
        encBits
        (fun q => C * ((encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg))
          encBool q).length + 1) ^ D)
        (fun q => ctOf q.1.1.1 q.1.1.2 (pkOf q.1.1.1 q.1.1.2)
          (if q.2 then ChoiceOut.msg₁ q.1.2 else ChoiceOut.msg₀ q.1.2)) := by
  let encQ := encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool
  let encCtIn := encProd (encProd encUnary encBits) (encProd encBits encMsg)
  let ctIn (q : ((ℕ × List Bool) × ChoiceOut Msg) × Bool) :=
    (q.1.1, (pkOf q.1.1.1 q.1.1.2, if q.2 then ChoiceOut.msg₁ q.1.2 else ChoiceOut.msg₀ q.1.2))
  have hctInPoly : ComputableInPolyTime ctIn encQ encCtIn := by
    dsimp only [ctIn, encQ, encCtIn, encChoiceOut]; fun_prop
  obtain ⟨cIn, dIn, hInComp⟩ := computableInPolyTime_exists_timeAndSpace hctInPoly
  obtain ⟨cLen, dLen, hctInLen⟩ := hctInPoly.isPPTOn.length_le
  obtain ⟨tCt, hCtPB, hCtTime⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hct
  obtain ⟨cCt, dCt, hCtLe⟩ := hCtPB.exists_le
  obtain ⟨cOut, dOut, hOutLe⟩ := hct.length_le
  have hctL : ∀ q, (encCtIn (ctIn q)).length + 1 ≤
      (cLen + 1) * ((encQ q).length + 1) ^ dLen := fun q => by
    have h1 := Nat.succ_pos (encQ q).length
    have hl := hctInLen q (ctIn q) (by simp)
    have hp := Nat.one_le_pow dLen _ h1
    nlinarith
  let D := max dIn (dLen * dCt)
  refine ⟨2 * cIn + cCt * (cLen + 1) ^ dCt + 4, D, cOut * (cLen + 1) ^ dOut, dLen * dOut,
    fun q ct hctSup => ?_, ?_⟩
  · exact (hOutLe (ctIn q) ct hctSup).trans (mul_pow_le_scale (Nat.succ_pos _) le_rfl (hctL q))
  · refine (hCtTime.preprocess hInComp).mono fun q => ?_
    have h1 : 1 ≤ (encQ q).length + 1 := Nat.succ_pos _
    have hIn : cIn * ((encQ q).length + 1) ^ dIn ≤ cIn * ((encQ q).length + 1) ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (le_max_left dIn (dLen * dCt)))
    have hctStep := (hCtLe (ctIn q)).trans (mul_pow_le_scale (c := cCt) (D := D) h1
      (le_max_right dIn (dLen * dCt)) (hctL q))
    have h4 : 4 ≤ 4 * ((encQ q).length + 1) ^ D := by
      simpa using Nat.mul_le_mul_left 4 (Nat.one_le_pow D _ h1)
    nlinarith

private theorem computesInTimeOn_wordGuess {Msg : Type} {encMsg : Msg ↪ List Bool}
    (ctLen : ℕ → ℕ → ℕ) (cOut dOut : ℕ)
    {ctOf : ℕ → List Bool → List Bool → Msg → ProbComp (List Bool)}
    {pkOf : ℕ → List Bool → List Bool}
    (hOut : ∀ q : ((ℕ × List Bool) × ChoiceOut Msg) × Bool, ∀ ct ∈
      (ProbComp.eval (ctOf q.1.1.1 q.1.1.2 (pkOf q.1.1.1 q.1.1.2)
        (if q.2 then ChoiceOut.msg₁ q.1.2 else ChoiceOut.msg₀ q.1.2))).support,
      ct.length ≤ cOut * ((encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg))
        encBool q).length + 1) ^ dOut)
    (hctLen : ∀ κ word pk msg ct, ct ∈ (ProbComp.eval (ctOf κ word pk msg)).support →
      ct.length ≤ ctLen κ word.length) :
    ∃ C D : ℕ, ∀ (adversary : AdversaryOf Msg) (TG : ℕ → ℕ),
      ComputesInTimeOn encGuessInput encBool (fun p => TG (encGuessInput p).length)
        (fun ⟨κ, st, ct⟩ => adversary.guess κ st ct) →
      ∃ t : (((ℕ × List Bool) × ChoiceOut Msg) × Bool) × List Bool → ℕ,
        ComputesInTimeOn (encProd (encProd (encProd (encProd encUnary encBits)
            (encChoiceOut encMsg)) encBool) encBits) encBool t
          (fun z => adversary.guess z.1.1.1.1 (ChoiceOut.state z.1.1.2) z.2) ∧
        ∀ q ct, ct ∈ (ProbComp.eval (ctOf q.1.1.1 q.1.1.2 (pkOf q.1.1.1 q.1.1.2)
            (if q.2 then ChoiceOut.msg₁ q.1.2 else ChoiceOut.msg₀ q.1.2))).support →
          t (q, ct) ≤ C * ((encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg))
            encBool q).length + 1) ^ D +
            mono2D (fun _ => TG) 0 (2 * q.1.1.1 + 2 * (ChoiceOut.state q.1.2).length +
              ctLen q.1.1.1 q.1.1.2.length + 4) := by
  let encQ := encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool
  let guessIn (z : (((ℕ × List Bool) × ChoiceOut Msg) × Bool) × List Bool) :=
    (z.1.1.1.1, ChoiceOut.state z.1.1.2, z.2)
  have hguessInPoly : ComputableInPolyTime guessIn (encProd encQ encBits) encGuessInput := by
    dsimp only [guessIn, encQ, encGuessInput, encChoiceOut]; fun_prop
  obtain ⟨cGIn, dGIn, hGInComp⟩ := computableInPolyTime_exists_timeAndSpace hguessInPoly
  let D := max 1 (max 1 dOut * dGIn)
  refine ⟨(2 * cGIn + 4) * (2 * cOut + 3) ^ dGIn, D,
    fun adversary TG hTG => ⟨_, (hTG.preprocess hGInComp), fun q ct hctSup => ?_⟩⟩
  have h1 : 1 ≤ (encQ q).length + 1 := Nat.succ_pos _
  have hZ : (encProd encQ encBits (q, ct)).length + 1 ≤
      (2 * cOut + 3) * ((encQ q).length + 1) ^ max 1 dOut := by
    have hlenZ : (encProd encQ encBits (q, ct)).length ≤ 2 * (encQ q).length + ct.length + 1 := by
      enc_len
    have hqPow := Nat.le_self_pow (by omega : max 1 dOut ≠ 0) ((encQ q).length + 1)
    have hctPow := Nat.pow_le_pow_right h1 (le_max_right 1 dOut)
    have hp1 := Nat.one_le_pow (max 1 dOut) _ h1
    have hctB := hOut q ct hctSup
    nlinarith
  have hG1 := mul_pow_le_scale (c := 2 * cGIn + 4) (d := dGIn) (D := D) h1 (le_max_right 1 _) hZ
  have hpowG : 4 ≤ 4 * ((encProd encQ encBits (q, ct)).length + 1) ^ dGIn := by
    simpa using Nat.mul_le_mul_left 4 (Nat.one_le_pow dGIn _ (Nat.succ_pos _))
  have hGInL : (encGuessInput (guessIn (q, ct))).length ≤
      2 * q.1.1.1 + 2 * (ChoiceOut.state q.1.2).length + ctLen q.1.1.1 q.1.1.2.length + 4 := by
    have hctB' := hctLen q.1.1.1 q.1.1.2 (pkOf q.1.1.1 q.1.1.2)
      (if q.2 then ChoiceOut.msg₁ q.1.2 else ChoiceOut.msg₀ q.1.2) ct hctSup
    have hlenG : (encGuessInput (guessIn (q, ct))).length ≤
        2 * q.1.1.1 + 2 * (ChoiceOut.state q.1.2).length + ct.length + 4 := by
      dsimp only [guessIn]; enc_len [encGuessInput]
    omega
  have hG2 := le_trans (le_mono2D (fun _ => TG) 0 (encGuessInput (guessIn (q, ct))).length)
    (mono2D_mono (fun _ => TG) le_rfl hGInL)
  dsimp only [encQ] at hG1 hpowG ⊢
  nlinarith

private theorem computesInTimeOn_wordThen {Msg : Type} {encMsg : Msg ↪ List Bool}
    {pkOf : ℕ → List Bool → List Bool}
    {ctOf : ℕ → List Bool → List Bool → Msg → ProbComp (List Bool)}
    (ctLen : ℕ → ℕ → ℕ)
    (hpk : ComputableInPolyTime (fun p : ℕ × List Bool => pkOf p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hct : IsPPTOn (encProd (encProd encUnary encBits) (encProd encBits encMsg)) encBits
      (fun q => ctOf q.1.1 q.1.2 q.2.1 q.2.2))
    (hctLen : ∀ κ word pk msg ct, ct ∈ (ProbComp.eval (ctOf κ word pk msg)).support →
      ct.length ≤ ctLen κ word.length) :
    ∃ C D : ℕ, ∀ (adversary : AdversaryOf Msg) (TG : ℕ → ℕ),
      ComputesInTimeOn encGuessInput encBool (fun p => TG (encGuessInput p).length)
        (fun ⟨κ, st, ct⟩ => adversary.guess κ st ct) →
      ComputesInTimeOn (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool)
        encBool
        (fun q => C * ((encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg))
          encBool q).length + 1) ^ D +
          mono2D (fun _ => TG) 0
            (2 * q.1.1.1 + 2 * (ChoiceOut.state q.1.2).length +
              ctLen q.1.1.1 q.1.1.2.length + 4))
        (wordThen pkOf ctOf adversary) := by
  let encQ := encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool
  obtain ⟨cCt, dCt, cOut, dOut, hOut, hCt⟩ := computesInTimeOn_wordCt hpk hct
  obtain ⟨cG, dG, hG⟩ := computesInTimeOn_wordGuess ctLen cOut dOut hOut hctLen
  obtain ⟨c₀, hbind⟩ := ComputesInTimeOn.bind_with (input := encQ)
  let D := max 1 (max dCt dG)
  refine ⟨c₀ + 2 * cCt + cG + 4, D, fun adversary TG hTG => ?_⟩
  obtain ⟨tG, htG, hGb⟩ := hG adversary TG hTG
  let t2p (q : ((ℕ × List Bool) × ChoiceOut Msg) × Bool) :=
    cG * ((encQ q).length + 1) ^ D + mono2D (fun _ => TG) 0 (2 * q.1.1.1 +
      2 * (ChoiceOut.state q.1.2).length + ctLen q.1.1.1 q.1.1.2.length + 4)
  refine (hbind hCt htG (t₂' := t2p) fun q ct hctSup => ?_).mono fun q => ?_
  · have h1 := Nat.succ_pos (encQ q).length
    have hpowG := Nat.pow_le_pow_right h1 (show dG ≤ D by omega)
    exact (hGb q ct hctSup).trans (by dsimp only [t2p]; nlinarith)
  · have h1 : 1 ≤ (encQ q).length + 1 := Nat.succ_pos _
    have hc0 := Nat.mul_le_mul_left c₀ (Nat.le_self_pow (by omega : D ≠ 0) ((encQ q).length + 1))
    have hcCt := Nat.mul_le_mul_left cCt (Nat.pow_le_pow_right h1 (show dCt ≤ D by omega))
    have hpow := Nat.one_le_pow D _ h1
    dsimp only [t2p, encQ] at hc0 hcCt hpow ⊢
    nlinarith

private theorem computesInTimeOn_wordGuarded {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {pkOf : ℕ → List Bool → List Bool}
    {ctOf : ℕ → List Bool → List Bool → Msg → ProbComp (List Bool)}
    (ctLen : ℕ → ℕ → ℕ)
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × Msg × Msg => valid p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encChallengePairInput encMsg) encBool)
    (hpk : ComputableInPolyTime (fun p : ℕ × List Bool => pkOf p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hct : IsPPTOn (encProd (encProd encUnary encBits) (encProd encBits encMsg)) encBits
      (fun q => ctOf q.1.1 q.1.2 q.2.1 q.2.2))
    (hctLen : ∀ κ word pk msg ct, ct ∈ (ProbComp.eval (ctOf κ word pk msg)).support →
      ct.length ≤ ctLen κ word.length) :
    ∃ C D : ℕ, ∀ (adversary : AdversaryOf Msg) (TG : ℕ → ℕ),
      ComputesInTimeOn encGuessInput encBool (fun p => TG (encGuessInput p).length)
        (fun ⟨κ, st, ct⟩ => adversary.guess κ st ct) →
      ComputesInTimeOn (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool)
        encBool
        (fun q => C * ((encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg))
          encBool q).length + 1) ^ D +
          4 * mono2D (fun _ => TG) 0
            (2 * q.1.1.1 + 2 * (ChoiceOut.state q.1.2).length +
              ctLen q.1.1.1 q.1.1.2.length + 4))
        (wordGuarded valid pkOf ctOf adversary) := by
  let encQ := encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool
  let validIn (q : ((ℕ × List Bool) × ChoiceOut Msg) × Bool) :=
    (q.1.1.1, pkOf q.1.1.1 q.1.1.2, ChoiceOut.msg₀ q.1.2, ChoiceOut.msg₁ q.1.2)
  have hvalidQ : ComputableInPolyTime (fun q => valid (validIn q).1 (validIn q).2.1
      (validIn q).2.2.1 (validIn q).2.2.2) encQ encBool := by
    refine hvalid.comp ?_
    dsimp only [validIn, encQ, encChallengePairInput, encChoiceOut]; fun_prop
  obtain ⟨cv, dv, hvComp⟩ := computableInPolyTime_exists_timeAndSpace hvalidQ
  obtain ⟨cT, dT, hthen⟩ := computesInTimeOn_wordThen ctLen hpk hct hctLen
  let D := max 1 (max dv dT)
  refine ⟨4 * cv + 2 + 4 * cT + 29, D, fun adversary TG hTG => ?_⟩
  refine ((hthen adversary TG hTG).condFalse hvComp).mono fun q => ?_
  have h1 : 1 ≤ (encQ q).length + 1 := Nat.succ_pos _
  have htv : cv * ((encQ q).length + 1) ^ dv ≤ cv * ((encQ q).length + 1) ^ D :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (by omega))
  have hlen : (encQ q).length ≤ ((encQ q).length + 1) ^ D :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_self_pow (by omega) _)
  have hcT : cT * ((encQ q).length + 1) ^ dT ≤ cT * ((encQ q).length + 1) ^ D :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (by omega))
  have hpow : 1 ≤ ((encQ q).length + 1) ^ D := Nat.one_le_pow _ _ h1
  dsimp only [encQ] at htv hlen hcT ⊢
  nlinarith

private theorem computesInTimeOn_wordTailNone {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {pkOf : ℕ → List Bool → List Bool}
    {ctOf : ℕ → List Bool → List Bool → Msg → ProbComp (List Bool)}
    (ctLen : ℕ → ℕ → ℕ) (cG dG : ℕ)
    (hguard : ∀ (adversary : AdversaryOf Msg) (TG : ℕ → ℕ),
      ComputesInTimeOn encGuessInput encBool (fun p => TG (encGuessInput p).length)
        (fun ⟨κ, st, ct⟩ => adversary.guess κ st ct) →
      ComputesInTimeOn (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool)
        encBool (fun q => cG * ((encProd (encProd (encProd encUnary encBits)
          (encChoiceOut encMsg)) encBool q).length + 1) ^ dG +
          4 * mono2D (fun _ => TG) 0 (2 * q.1.1.1 + 2 * (ChoiceOut.state q.1.2).length +
            ctLen q.1.1.1 q.1.1.2.length + 4))
        (wordGuarded valid pkOf ctOf adversary)) :
    ∃ C D : ℕ, ∀ (adversary : AdversaryOf Msg) (TG : ℕ → ℕ),
      ComputesInTimeOn encGuessInput encBool (fun p => TG (encGuessInput p).length)
        (fun ⟨κ, st, ct⟩ => adversary.guess κ st ct) →
      ComputesInTimeOn (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool
        (fun p => C * ((encProd (encProd encUnary encBits)
            (encChoiceOut encMsg) p).length + 1) ^ D +
          8 * mono2D (fun _ => TG) 0 (2 * p.1.1 + 2 * (ChoiceOut.state p.2).length +
            ctLen p.1.1 p.1.2.length + 4))
        (wordTail valid pkOf ctOf none adversary) := by
  let encMid := encProd (encProd encUnary encBits) (encChoiceOut encMsg)
  let encQ := encProd encMid encBool
  have hxorPoly : ComputableInPolyTime
      (fun z : (((ℕ × List Bool) × ChoiceOut Msg) × Bool) × Bool => z.2 ^^ z.1.2)
      (encProd encQ encBool) encBool := by
    refine (ComputableInPolyTime.of_finite (encIn := encProd encBool encBool) (encOut := encBool)
      fun p : Bool × Bool => p.1 ^^ p.2).comp
      (g := fun z : (((ℕ × List Bool) × ChoiceOut Msg) × Bool) × Bool => (z.2, z.1.2)) ?_
    dsimp only [encQ, encMid]; fun_prop
  obtain ⟨cx, dx, hxComp⟩ := computableInPolyTime_exists_timeAndSpace hxorPoly
  obtain ⟨c₀, hmap⟩ := ComputesInTimeOn.map_with (input := encQ)
  obtain ⟨c₁, hbind⟩ := ComputesInTimeOn.bind_with (input := encMid)
  let D := max 1 (max dG dx)
  refine ⟨c₁ + c₀ * 3 + 2 * cG * 3 ^ dG + cx * 7 ^ dx + 10, D, fun adversary TG hTG => ?_⟩
  have hqLen : ∀ (p : (ℕ × List Bool) × ChoiceOut Msg) (b : Bool),
      (encQ (p, b)).length + 1 ≤ 3 * ((encMid p).length + 1) := fun p b => by
    have h1 : (encQ (p, b)).length ≤ 2 * (encMid p).length + (encBool b).length + 1 := by
      dsimp only [encQ]; enc_len
    have h2 : (encBool b).length = 1 := by cases b <;> rfl
    omega
  have hstep := hmap (hguard adversary TG hTG) (f := fun q g => g ^^ q.2) hxComp
    (tf' := fun q => cx * 7 ^ dx * ((encMid q.1).length + 1) ^ D) fun q g _ => by
    have hz : (encProd encQ encBool (q, g)).length + 1 ≤ 7 * ((encMid q.1).length + 1) := by
      have h1q : (encProd encQ encBool (q, g)).length ≤
          2 * (encQ q).length + (encBool g).length + 1 := by enc_len
      have h2q : (encBool g).length = 1 := by cases g <;> rfl
      have h2 := hqLen q.1 q.2
      change (encQ q).length + 1 ≤ 3 * ((encMid q.1).length + 1) at h2
      omega
    exact (mul_pow_le_lin (c := cx) (d := dx) (D := D)
      (Nat.succ_pos (encMid q.1).length) (by omega) hz).trans_eq (by simp)
  have htot := hbind (ComputesInTimeOn.uniform_bool encMid)
    (second := fun p b => (fun g => g ^^ b) <$> wordGuarded valid pkOf ctOf adversary (p, b))
    hstep (t₂' := fun p => (c₀ * 3 + 2 * cG * 3 ^ dG + cx * 7 ^ dx + 4) *
        ((encMid p).length + 1) ^ D + 8 * mono2D (fun _ => TG) 0
          (2 * p.1.1 + 2 * (ChoiceOut.state p.2).length + ctLen p.1.1 p.1.2.length + 4))
    fun p b _ => by
      have h1 : 1 ≤ (encMid p).length + 1 := Nat.succ_pos _
      have hc0 : c₀ * ((encQ (p, b)).length + 1) ≤ c₀ * 3 * ((encMid p).length + 1) ^ D := by
        simpa using mul_pow_le_lin (c := c₀) (d := 1) (D := D) h1 (by omega) (hqLen p b)
      have hG := mul_pow_le_lin (c := cG) (d := dG) (D := D) h1 (by omega) (hqLen p b)
      have hpow := Nat.one_le_pow D _ h1
      dsimp only [encMid, encQ] at *
      nlinarith
  refine (htot.mono fun p => ?_).congr fun p => by
    simp [wordTail, ProbComp.eval_bind, PMF.map, Function.comp_def]
  have hc1 := Nat.mul_le_mul_left c₁
    (Nat.le_self_pow (by omega : D ≠ 0) ((encMid p).length + 1))
  have hpow := Nat.one_le_pow D _ (Nat.succ_pos (encMid p).length)
  dsimp only [encMid] at *
  nlinarith

private theorem wordTailSome_step {b : Bool} {cP dP Csum D cG dG L Q G : ℕ}
    (hcb : cP ≤ Csum) (hdP : dP ≤ D) (hdG : dG ≤ D)
    (h0 : Q ≤ 2 * L + (encBool b).length + 1) :
    2 * (cP * (L + 1) ^ dP) + (cG * (Q + 1) ^ dG + 4 * G) + 4 ≤
      (2 * Csum + cG * 3 ^ dG + 4) * (L + 1) ^ D + 8 * G := by
  have h1 : 1 ≤ L + 1 := Nat.succ_pos _
  have hb : (encBool b).length = 1 := by cases b <;> rfl
  have hq : Q + 1 ≤ 3 * (L + 1) := by omega
  have hG := mul_pow_le_lin (c := cG) (d := dG) (D := D) h1 hdG hq
  have hpow := Nat.one_le_pow D _ h1
  have hle : cP * (L + 1) ^ dP ≤ Csum * (L + 1) ^ D :=
    Nat.mul_le_mul hcb (Nat.pow_le_pow_right h1 hdP)
  nlinarith

private theorem computesInTimeOn_wordTailSome {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {pkOf : ℕ → List Bool → List Bool}
    {ctOf : ℕ → List Bool → List Bool → Msg → ProbComp (List Bool)}
    (ctLen : ℕ → ℕ → ℕ) (cG dG : ℕ)
    (hguard : ∀ (adversary : AdversaryOf Msg) (TG : ℕ → ℕ),
      ComputesInTimeOn encGuessInput encBool (fun p => TG (encGuessInput p).length)
        (fun ⟨κ, st, ct⟩ => adversary.guess κ st ct) →
      ComputesInTimeOn (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool)
        encBool (fun q => cG * ((encProd (encProd (encProd encUnary encBits)
          (encChoiceOut encMsg)) encBool q).length + 1) ^ dG +
          4 * mono2D (fun _ => TG) 0 (2 * q.1.1.1 + 2 * (ChoiceOut.state q.1.2).length +
            ctLen q.1.1.1 q.1.1.2.length + 4))
        (wordGuarded valid pkOf ctOf adversary)) :
    ∃ C D : ℕ, ∀ (b : Bool) (adversary : AdversaryOf Msg) (TG : ℕ → ℕ),
      ComputesInTimeOn encGuessInput encBool (fun p => TG (encGuessInput p).length)
        (fun ⟨κ, st, ct⟩ => adversary.guess κ st ct) →
      ComputesInTimeOn (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool
        (fun p => C * ((encProd (encProd encUnary encBits)
            (encChoiceOut encMsg) p).length + 1) ^ D +
          8 * mono2D (fun _ => TG) 0 (2 * p.1.1 + 2 * (ChoiceOut.state p.2).length +
            ctLen p.1.1 p.1.2.length + 4))
        (wordTail valid pkOf ctOf (some b) adversary) := by
  let encMid := encProd (encProd encUnary encBits) (encChoiceOut encMsg)
  let encQ := encProd encMid encBool
  have hpairPoly : ∀ b : Bool, ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ChoiceOut Msg => (p, b)) encMid encQ := fun b => by
    dsimp only [encQ, encMid]; exact .prod .id' (.const b)
  obtain ⟨cP0, dP0, hP0⟩ := computableInPolyTime_exists_timeAndSpace (hpairPoly false)
  obtain ⟨cP1, dP1, hP1⟩ := computableInPolyTime_exists_timeAndSpace (hpairPoly true)
  let D := max 1 (max dG (max dP0 dP1))
  refine ⟨2 * (cP0 + cP1) + cG * 3 ^ dG + 4, D, fun b adversary TG hTG => ?_⟩
  cases b
  · exact ((hguard adversary TG hTG).preprocess hP0).mono fun p =>
      wordTailSome_step (b := false) (Nat.le_add_right _ _) (by omega) (by omega)
        (by dsimp only [encQ, encMid]; enc_len)
  · exact ((hguard adversary TG hTG).preprocess hP1).mono fun p =>
      wordTailSome_step (b := true) (Nat.le_add_left _ _) (by omega) (by omega)
        (by dsimp only [encQ, encMid]; enc_len)

private theorem computesInTimeOn_wordTail {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {pkOf : ℕ → List Bool → List Bool}
    {ctOf : ℕ → List Bool → List Bool → Msg → ProbComp (List Bool)}
    (ctLen : ℕ → ℕ → ℕ)
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × Msg × Msg => valid p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encChallengePairInput encMsg) encBool)
    (hpk : ComputableInPolyTime (fun p : ℕ × List Bool => pkOf p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hct : IsPPTOn (encProd (encProd encUnary encBits) (encProd encBits encMsg)) encBits
      (fun q => ctOf q.1.1 q.1.2 q.2.1 q.2.2))
    (hctLen : ∀ κ word pk msg ct, ct ∈ (ProbComp.eval (ctOf κ word pk msg)).support →
      ct.length ≤ ctLen κ word.length) :
    ∃ C D : ℕ, ∀ (fixedBit : Option Bool) (adversary : AdversaryOf Msg) (TG : ℕ → ℕ),
      ComputesInTimeOn encGuessInput encBool (fun p => TG (encGuessInput p).length)
        (fun ⟨κ, st, ct⟩ => adversary.guess κ st ct) →
      ComputesInTimeOn (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool
        (fun p => C * ((encProd (encProd encUnary encBits)
            (encChoiceOut encMsg) p).length + 1) ^ D +
          8 * mono2D (fun _ => TG) 0 (2 * p.1.1 + 2 * (ChoiceOut.state p.2).length +
            ctLen p.1.1 p.1.2.length + 4))
        (wordTail valid pkOf ctOf fixedBit adversary) := by
  let encMid := encProd (encProd encUnary encBits) (encChoiceOut encMsg)
  obtain ⟨cG, dG, hguard⟩ := computesInTimeOn_wordGuarded ctLen hvalid hpk hct hctLen
  obtain ⟨cN, dN, hnone⟩ := computesInTimeOn_wordTailNone ctLen cG dG hguard
  obtain ⟨cS, dS, hsome⟩ := computesInTimeOn_wordTailSome ctLen cG dG hguard
  refine ⟨max cN cS, max dN dS, fun fixedBit adversary TG hTG => ?_⟩
  cases fixedBit
  · exact (hnone adversary TG hTG).mono fun p => Nat.add_le_add_right (Nat.mul_le_mul
      (le_max_left cN cS) (Nat.pow_le_pow_right (Nat.succ_pos (encMid p).length)
        (le_max_left dN dS))) _
  · exact (hsome _ adversary TG hTG).mono fun p => Nat.add_le_add_right (Nat.mul_le_mul
      (le_max_right cN cS) (Nat.pow_le_pow_right (Nat.succ_pos (encMid p).length)
        (le_max_right dN dS))) _

private theorem wordDist_step_le {Msg : Type} {encMsg : Msg ↪ List Bool}
    {pkOf : ℕ → List Bool → List Bool} (pkLen ctLen : ℕ → ℕ → ℕ)
    (hpkLen : ∀ κ word, (pkOf κ word).length ≤ pkLen κ word.length)
    {adversary : AdversaryOf Msg} {TC : ℕ → ℕ → ℕ} (TG : ℕ → ℕ)
    (hTC : ComputesInTime (encChoiceOut encMsg) TC adversary.choose)
    {cT dT D : ℕ} (hdT : dT ≤ D) {p : ℕ × List Bool} {choice : ChoiceOut Msg}
    (hchSup : choice ∈ (ProbComp.eval (adversary.choose p.1 (pkOf p.1 p.2))).support) :
    let M := mono2D TC p.1 (pkLen p.1 p.2.length)
    let encW := encProd encUnary encBits
    let encMid := encProd encW (encChoiceOut encMsg)
    cT * ((encMid (p, choice)).length + 1) ^ dT + 8 * mono2D (fun _ => TG) 0 (2 * p.1 +
        2 * (ChoiceOut.state choice).length + ctLen p.1 p.2.length + 4) ≤
      cT * 7 ^ dT * (p.1 + p.2.length + M + 1) ^ D +
        8 * mono2D (fun _ => TG) 0 (2 * p.1 + 2 * M + ctLen p.1 p.2.length + 4) := by
  intro M encW encMid
  have hW : (encW p).length + 1 ≤ 3 * (p.1 + p.2.length + M + 1) := by
    have : (encW p).length ≤ 2 * p.1 + p.2.length + 1 := by dsimp only [encW]; enc_len
    omega
  have hchL : (encChoiceOut encMsg choice).length ≤ M :=
    (hTC.on.length_le (p.1, pkOf p.1 p.2) hchSup).trans
      (le_trans (le_mono2D TC p.1 _) (mono2D_mono TC le_rfl (hpkLen p.1 p.2)))
  have hmid : (encMid (p, choice)).length + 1 ≤ 7 * (p.1 + p.2.length + M + 1) := by
    have h1 : (encMid (p, choice)).length ≤
        2 * (encW p).length + (encChoiceOut encMsg choice).length + 1 := by
      dsimp only [encMid]; enc_len
    omega
  have hG1 := mul_pow_le_lin (c := cT) (d := dT) (D := D) (Nat.succ_pos _) hdT hmid
  have hst : (ChoiceOut.state choice).length ≤ M := by
    have hlenS : (ChoiceOut.state choice).length ≤ (encChoiceOut encMsg choice).length := by
      simp only [encChoiceOut, length_encProd, ChoiceOut.state, encBits_apply]; omega
    omega
  exact Nat.add_le_add hG1 (Nat.mul_le_mul_left 8
    (mono2D_mono (fun _ => TG) (le_rfl : 0 ≤ 0) (by omega)))

/-- Explicit halting-time reduction bound for `Encryption.wordDistinguisher` with message encoding
`encMsg`, admissibility `valid`, key extractor `pkOf`, ciphertext builder `ctOf`, and optional fixed
bit `fixedBit`. The outer constants `C, D` depend only on `(valid, pkOf, ctOf)`—never on
`fixedBit`, `adversary`, `TC`, or `TG`. -/
theorem exists_computesInTime_wordDistinguisher {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {pkOf : ℕ → List Bool → List Bool}
    {ctOf : ℕ → List Bool → List Bool → Msg → ProbComp (List Bool)}
    (pkLen ctLen : ℕ → ℕ → ℕ)
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × Msg × Msg => valid p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encChallengePairInput encMsg) encBool)
    (hpk : ComputableInPolyTime (fun p : ℕ × List Bool => pkOf p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hct : IsPPTOn (encProd (encProd encUnary encBits) (encProd encBits encMsg)) encBits
      (fun q => ctOf q.1.1 q.1.2 q.2.1 q.2.2))
    (hpkLen : ∀ κ word, (pkOf κ word).length ≤ pkLen κ word.length)
    (hctLen : ∀ κ word pk msg ct, ct ∈ (ProbComp.eval (ctOf κ word pk msg)).support →
      ct.length ≤ ctLen κ word.length) :
    ∃ C D : ℕ, ∀ (fixedBit : Option Bool) (adversary : AdversaryOf Msg)
      (TC : ℕ → ℕ → ℕ) (TG : ℕ → ℕ),
      ComputesInTime (encChoiceOut encMsg) TC adversary.choose →
      ComputesInTimeOn encGuessInput encBool (fun p => TG (encGuessInput p).length)
        (fun ⟨κ, st, ct⟩ => adversary.guess κ st ct) →
      ComputesInTime encBool
        (fun κ wordLen =>
          let M := mono2D TC κ (pkLen κ wordLen)
          C * (κ + wordLen + M + 1) ^ D +
            8 * mono2D (fun _ => TG) 0 (2 * κ + 2 * M + ctLen κ wordLen + 4))
        (wordDistinguisher valid pkOf ctOf fixedBit adversary) := by
  let encW := encProd encUnary encBits
  have hpkInPoly : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, pkOf p.1 p.2)) encW encW :=
    .prod (ComputableInPolyTime.fst encUnary encBits) hpk
  obtain ⟨cpk, dpk, hpkComp⟩ := computableInPolyTime_exists_timeAndSpace hpkInPoly
  obtain ⟨cT, dT, htail⟩ := computesInTimeOn_wordTail ctLen hvalid hpk hct hctLen
  obtain ⟨c₀, hbind⟩ := ComputesInTimeOn.bind_with (input := encW)
  let D := max 1 (max dpk dT)
  refine ⟨c₀ * 3 + 4 * cpk * 3 ^ dpk + cT * 7 ^ dT + 14, D,
    fun fixedBit adversary TC TG hTC hTG => ?_⟩
  let M : ℕ × List Bool → ℕ := fun p => mono2D TC p.1 (pkLen p.1 p.2.length)
  have hW : ∀ p : ℕ × List Bool, (encW p).length + 1 ≤ 3 * (p.1 + p.2.length + M p + 1) :=
    fun p => by have : (encW p).length ≤ 2 * p.1 + p.2.length + 1 := by dsimp only [encW]; enc_len
                omega
  have hchoose : ComputesInTimeOn encW (encChoiceOut encMsg)
      (fun p => 2 * cpk * 3 ^ dpk * (p.1 + p.2.length + M p + 1) ^ D + M p + 4)
      (fun p => adversary.choose p.1 (pkOf p.1 p.2)) := by
    refine (hTC.on.preprocess hpkComp).mono fun p => ?_
    have htpk := mul_pow_le_lin (c := 2 * cpk) (d := dpk) (D := D) (Nat.succ_pos _)
      (by omega) (hW p)
    have hTCp := le_trans (le_mono2D TC p.1 _) (mono2D_mono TC le_rfl (hpkLen p.1 p.2))
    dsimp only [M] at *; nlinarith
  have hcomp := hbind hchoose
    (second := fun p ch => wordTail valid pkOf ctOf fixedBit adversary (p, ch))
    (htail fixedBit adversary TG hTG)
    (t₂' := fun p => cT * 7 ^ dT * (p.1 + p.2.length + M p + 1) ^ D +
      8 * mono2D (fun _ => TG) 0 (2 * p.1 + 2 * M p + ctLen p.1 p.2.length + 4))
    fun p choice hchSup => wordDist_step_le pkLen ctLen hpkLen TG hTC (by omega : dT ≤ D) hchSup
  refine (hcomp.mono fun p => ?_).congr fun p => (eval_wordDistinguisher _ _ _ _ _ _ _).symm
  have h1 : 1 ≤ p.1 + p.2.length + M p + 1 := Nat.succ_pos _
  have hpow := Nat.one_le_pow D _ h1
  have hc0 : c₀ * ((encW p).length + 1) ≤ c₀ * 3 * (p.1 + p.2.length + M p + 1) ^ D := by
    have := Nat.le_self_pow (by omega : D ≠ 0) (p.1 + p.2.length + M p + 1)
    nlinarith [hW p]
  have hM : M p ≤ (p.1 + p.2.length + M p + 1) ^ D :=
    Nat.le_trans (by omega) (Nat.le_self_pow (by omega : D ≠ 0) _)
  dsimp only [M] at *; nlinarith

end WordDistinguisher

section LoRDistinguisher

private theorem inv_lorRunConst {Msg : Type}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} (ctLen : ℕ → ℕ → ℕ)
    (hctLen : ∀ κ pk msg ct, ct ∈ (ProbComp.eval (encrypt κ pk msg)).support →
      ct.length ≤ ctLen κ pk.length)
    {stGrow : ℕ → ℕ} {adversary : LoRAdversaryOf Msg}
    (hstGrow : ∀ κ st tr ch, ch ∈ (ProbComp.eval (adversary.query κ st tr)).support →
      (ChoiceOut.state ch).length ≤ st.length + stGrow κ)
    {κ : ℕ} {pk : List Bool} {bit : Bool} {init : List Bool × List (List Bool)} :
    ∀ i ls, ls ∈ (ProbComp.eval (lorRun encrypt adversary κ pk bit i init)).support →
      ls.1.length ≤ init.1.length + i * stGrow κ ∧
        (encList encBits ls.2).length ≤
          (encList encBits init.2).length + i * (2 * ctLen κ pk.length + 1) := by
  intro i ls hls
  refine ProbComp.iterate_invariant i _ init
    (fun k s => s.1.length ≤ init.1.length + k * stGrow κ ∧
      (encList encBits s.2).length ≤
        (encList encBits init.2).length + k * (2 * ctLen κ pk.length + 1))
    (by simp) (fun k hk s hs next hnext => ?_) ls hls
  simp only [lorStepOn, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hnext
  obtain ⟨ch, hch, ct, hct, rfl⟩ := hnext
  have h1 := hstGrow κ s.1 s.2 ch hch
  have h2 := hctLen κ pk (if bit then ChoiceOut.msg₁ ch else ChoiceOut.msg₀ ch) ct hct
  have henc : (encList encBits (ct :: s.2)).length =
      2 * ct.length + 1 + (encList encBits s.2).length := by
    simp only [encList_cons, List.length_append, length_delimit, encBits_apply]
  refine ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩

private theorem computesInTimeOn_lorStepEnc {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨κ, pk, msg⟩ => encrypt κ pk msg)) :
    ∃ C D cOut dOut : ℕ,
      (∀ u : ((ℕ × List Bool × Bool) × (List Bool × List (List Bool))) × ChoiceOut Msg,
        ∀ ct ∈ (ProbComp.eval (encrypt u.1.1.1 u.1.1.2.1
          (if u.1.1.2.2 then ChoiceOut.msg₁ u.2 else ChoiceOut.msg₀ u.2))).support,
          ct.length ≤ cOut * ((encProd (encProd (encProd encUnary (encProd encBits encBool))
            encLoRLoopState) (encChoiceOut encMsg) u).length + 1) ^ dOut) ∧
      ComputesInTimeOn (encProd (encProd (encProd encUnary (encProd encBits encBool))
          encLoRLoopState) (encChoiceOut encMsg)) encBits
        (fun u => C * ((encProd (encProd (encProd encUnary (encProd encBits encBool))
          encLoRLoopState) (encChoiceOut encMsg) u).length + 1) ^ D)
        (fun u => encrypt u.1.1.1 u.1.1.2.1
          (if u.1.1.2.2 then ChoiceOut.msg₁ u.2 else ChoiceOut.msg₀ u.2)) := by
  let encZ := encProd (encProd encUnary (encProd encBits encBool)) encLoRLoopState
  let encZC := encProd encZ (encChoiceOut encMsg)
  let eIn (u : ((ℕ × List Bool × Bool) × (List Bool × List (List Bool))) × ChoiceOut Msg) :=
    (u.1.1.1, u.1.1.2.1, if u.1.1.2.2 then ChoiceOut.msg₁ u.2 else ChoiceOut.msg₀ u.2)
  have heInPoly : ComputableInPolyTime eIn encZC (encKeyedInput encMsg) := by
    dsimp only [eIn, encZC, encZ, encKeyedInput, encChoiceOut, encLoRLoopState]; fun_prop
  obtain ⟨ce, de, heComp⟩ := computableInPolyTime_exists_timeAndSpace heInPoly
  obtain ⟨cELen, dELen, heLen⟩ := heInPoly.isPPTOn.length_le
  obtain ⟨tEnc, hEncPB, hEncTime⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hencrypt
  obtain ⟨cEnc, dEnc, hEncLe⟩ := hEncPB.exists_le
  obtain ⟨cOut, dOut, hOutLe⟩ := hencrypt.length_le
  have hEL : ∀ u, (encKeyedInput encMsg (eIn u)).length + 1 ≤
      (cELen + 1) * ((encZC u).length + 1) ^ dELen := fun u => by
    have hl := heLen u (eIn u) (by simp)
    have hp := Nat.one_le_pow dELen _ (Nat.succ_pos (encZC u).length)
    nlinarith
  let D := max de (dELen * dEnc)
  refine ⟨2 * ce + cEnc * (cELen + 1) ^ dEnc + 4, D, cOut * (cELen + 1) ^ dOut, dELen * dOut,
    fun u ct hctSup => ?_, ?_⟩
  · exact (hOutLe (eIn u) ct hctSup).trans (mul_pow_le_scale (Nat.succ_pos _) le_rfl (hEL u))
  · refine (hEncTime.preprocess heComp).mono fun u => ?_
    have h1 : 1 ≤ (encZC u).length + 1 := Nat.succ_pos _
    have hstep := (hEncLe _).trans (mul_pow_le_scale (c := cEnc) (D := D) h1
      (le_max_right de (dELen * dEnc)) (hEL u))
    have hte1 := Nat.mul_le_mul_left ce (Nat.pow_le_pow_right h1 (le_max_left de (dELen * dEnc)))
    have h4 := Nat.mul_le_mul_left 4 (Nat.one_le_pow D _ h1)
    nlinarith

private theorem computesInTimeOn_lorStepTail {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨κ, pk, msg⟩ => encrypt κ pk msg)) :
    ∃ C D : ℕ, ComputesInTimeOn
        (encProd (encProd (encProd encUnary (encProd encBits encBool)) encLoRLoopState)
          (encChoiceOut encMsg)) encLoRLoopState
        (fun u => C * ((encProd (encProd (encProd encUnary (encProd encBits encBool))
          encLoRLoopState) (encChoiceOut encMsg) u).length + 1) ^ D)
        (fun u => do
          let ct ← encrypt u.1.1.1 u.1.1.2.1
            (if u.1.1.2.2 then ChoiceOut.msg₁ u.2 else ChoiceOut.msg₀ u.2)
          pure (ChoiceOut.state u.2, ct :: u.1.2.2)) := by
  let encZ := encProd (encProd encUnary (encProd encBits encBool)) encLoRLoopState
  let encZC := encProd encZ (encChoiceOut encMsg)
  obtain ⟨cE, dE, cOut, dOut, hOut, hEnc⟩ := computesInTimeOn_lorStepEnc hencrypt
  let pack (v : (((ℕ × List Bool × Bool) × (List Bool × List (List Bool))) × ChoiceOut Msg) ×
      List Bool) := (ChoiceOut.state v.1.2, v.2 :: v.1.1.2.2)
  have hpackPoly : ComputableInPolyTime pack (encProd encZC encBits) encLoRLoopState := by
    dsimp only [pack, encZC, encZ, encChoiceOut, encLoRLoopState]; fun_prop
  obtain ⟨cp, dp, hpComp⟩ := computableInPolyTime_exists_timeAndSpace hpackPoly
  obtain ⟨c₁, hbind2⟩ := ComputesInTimeOn.bind_with (input := encZC)
  let D := max 1 (max dE (max 1 dOut * dp))
  refine ⟨c₁ + 2 * cE + cp * (2 * cOut + 3) ^ dp + 4, D, ?_⟩
  refine (hbind2 hEnc hpComp.computesInTimeOn
    (t₂' := fun u => cp * (2 * cOut + 3) ^ dp * ((encZC u).length + 1) ^ (max 1 dOut * dp))
    fun u ct hctSup => ?_).mono fun u => ?_
  · have h1 : 1 ≤ (encZC u).length + 1 := Nat.succ_pos _
    have hV : (encProd encZC encBits (u, ct)).length + 1 ≤
        (2 * cOut + 3) * ((encZC u).length + 1) ^ max 1 dOut := by
      have hv : (encProd encZC encBits (u, ct)).length ≤ 2 * (encZC u).length + ct.length + 1 := by
        enc_len
      have hp1 := Nat.le_self_pow (by omega : max 1 dOut ≠ 0) ((encZC u).length + 1)
      have hp2 := Nat.pow_le_pow_right h1 (le_max_right 1 dOut)
      have hp0 := Nat.one_le_pow (max 1 dOut) _ h1
      have hctB := hOut u ct hctSup
      nlinarith
    exact mul_pow_le_scale (c := cp) (d := dp) (D := max 1 dOut * dp) h1 le_rfl hV
  · set L := (encZC u).length + 1
    have h1 : 1 ≤ L := Nat.succ_pos _
    have hc1 := Nat.mul_le_mul_left c₁ (Nat.le_self_pow (by omega : D ≠ 0) L)
    have hcE : 2 * (cE * L ^ dE) ≤ 2 * cE * L ^ D :=
      (Nat.mul_assoc 2 cE (L ^ dE)).symm ▸
        Nat.mul_le_mul_left (2 * cE) (Nat.pow_le_pow_right h1 (by omega))
    have hcp := Nat.mul_le_mul_left (cp * (2 * cOut + 3) ^ dp)
      (Nat.pow_le_pow_right h1 (show max 1 dOut * dp ≤ D by omega))
    have h4 : 4 ≤ 4 * L ^ D := by simpa using Nat.mul_le_mul_left 4 (Nat.one_le_pow D _ h1)
    calc c₁ * L + 2 * (cE * L ^ dE) +
          cp * (2 * cOut + 3) ^ dp * L ^ (max 1 dOut * dp) + 4
        ≤ c₁ * L ^ D + 2 * cE * L ^ D + cp * (2 * cOut + 3) ^ dp * L ^ D + 4 * L ^ D :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc1 hcE) hcp) h4
      _ = (c₁ + 2 * cE + cp * (2 * cOut + 3) ^ dp + 4) * L ^ D := by ring

private theorem lorStep_finish_le {c₀ cq dq cT dT D wl B Q : ℕ}
    (h1 : 1 ≤ B) (hD : 1 ≤ D) (hwl : wl ≤ 10 * B) :
    c₀ * wl + 2 * (2 * cq * 10 ^ dq * B ^ D + Q + 4) + cT * 22 ^ dT * B ^ D + 4 ≤
      (c₀ * 10 + 4 * cq * 10 ^ dq + cT * 22 ^ dT + 14) * B ^ D + 2 * Q := by
  have hc0 : c₀ * wl ≤ c₀ * 10 * B ^ D := by
    simpa using mul_pow_le_lin (c := c₀) (d := 1) (D := D) h1 hD hwl
  have h12 : 12 ≤ 14 * B ^ D := by
    simpa using Nat.le_trans (by decide : 12 ≤ 14) (Nat.mul_le_mul_left 14 (Nat.one_le_pow D _ h1))
  calc c₀ * wl + 2 * (2 * cq * 10 ^ dq * B ^ D + Q + 4) + cT * 22 ^ dT * B ^ D + 4
      ≤ c₀ * 10 * B ^ D + 2 * (2 * cq * 10 ^ dq * B ^ D + Q + 4) +
          cT * 22 ^ dT * B ^ D + 4 := by omega
    _ = (c₀ * 10 + 4 * cq * 10 ^ dq + cT * 22 ^ dT) * B ^ D + 2 * Q + 12 := by ring
    _ ≤ (c₀ * 10 + 4 * cq * 10 ^ dq + cT * 22 ^ dT) * B ^ D + 2 * Q + 14 * B ^ D := by omega
    _ = (c₀ * 10 + 4 * cq * 10 ^ dq + cT * 22 ^ dT + 14) * B ^ D + 2 * Q := by ring

private theorem encLoRZ_len_le
    (z : (ℕ × List Bool × Bool) × (List Bool × List (List Bool))) :
    (encProd (encProd encUnary (encProd encBits encBool)) encLoRLoopState z).length ≤
      4 * z.1.1 + 4 * z.1.2.1.length + 2 * z.2.1.length +
        (encList encBits z.2.2).length + 9 := by
  have h0 : (encProd (encProd encUnary (encProd encBits encBool)) encLoRLoopState z).length ≤
      4 * z.1.1 + 4 * z.1.2.1.length + 2 * z.2.1.length +
        (encList encBits z.2.2).length + (encBool z.1.2.2).length + 8 := by
    enc_len [encLoRLoopState]
  have hb : (encBool z.1.2.2).length = 1 := by cases z.1.2.2 <;> rfl
  omega

private theorem encLoRZPair_len_le {q ctB stGrowB : ℕ} (Q : ℕ)
    (z : (ℕ × List Bool × Bool) × (List Bool × List (List Bool)))
    (ls : List Bool × List (List Bool))
    (hs1 : ls.1.length ≤ z.2.1.length + q * stGrowB)
    (hs2 : (encList encBits ls.2).length ≤ (encList encBits z.2.2).length + q * ctB) :
    (encProd (encProd (encProd encUnary (encProd encBits encBool)) encLoRLoopState)
        encLoRLoopState (z, ls)).length + 1 ≤
      25 * (z.1.1 + z.1.2.1.length + z.2.1.length + (encList encBits z.2.2).length +
        q * stGrowB + q * ctB + Q + 1) := by
  have hZ := encLoRZ_len_le z
  have hL : (encLoRLoopState ls).length ≤ 2 * ls.1.length + (encList encBits ls.2).length + 1 := by
    enc_len [encLoRLoopState]
  have hP0 : (encProd (encProd (encProd encUnary (encProd encBits encBool)) encLoRLoopState)
      encLoRLoopState (z, ls)).length ≤
      2 * (encProd (encProd encUnary (encProd encBits encBool)) encLoRLoopState z).length +
        (encLoRLoopState ls).length + 1 := by enc_len
  omega

private theorem encLoRStage_len_le {q ctB stGrowB : ℕ}
    (z : (ℕ × List Bool × Bool) × (List Bool × List (List Bool)))
    (ls : List Bool × List (List Bool))
    (hs1 : ls.1.length ≤ z.2.1.length + q * stGrowB)
    (hs2 : (encList encBits ls.2).length ≤ (encList encBits z.2.2).length + q * ctB) :
    (encLoRStageInput (z.1.1, ls.1, ls.2)).length ≤
      2 * z.1.1 + 2 * (z.2.1.length + q * stGrowB) +
        (encList encBits z.2.2).length + q * ctB + 4 := by
  have h0 : (encLoRStageInput (z.1.1, ls.1, ls.2)).length ≤
      2 * z.1.1 + 2 * ls.1.length + (encList encBits ls.2).length + 4 := by
    enc_len [encLoRStageInput]
  omega

private theorem computesInTimeOn_lorStep {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨κ, pk, msg⟩ => encrypt κ pk msg)) :
    ∃ C D : ℕ, ∀ (adversary : LoRAdversaryOf Msg) (TQ : ℕ → ℕ),
      ComputesInTimeOn encLoRStageInput (encChoiceOut encMsg)
        (fun p => TQ (encLoRStageInput p).length) (fun ⟨κ, st, tr⟩ => adversary.query κ st tr) →
      ComputesInTimeOn (encProd (encProd encUnary (encProd encBits encBool)) encLoRLoopState)
        encLoRLoopState
        (fun z =>
          let Q := mono2D (fun _ => TQ) 0 (encLoRStageInput (z.1.1, z.2.1, z.2.2)).length
          C * (z.1.1 + z.1.2.1.length + z.2.1.length + (encList encBits z.2.2).length + Q + 1) ^ D +
            2 * Q)
        (fun z => lorStepOn (fun _ _ _ _ => true) encrypt adversary z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  let encZ := encProd (encProd encUnary (encProd encBits encBool)) encLoRLoopState
  let encZC := encProd encZ (encChoiceOut encMsg)
  let qIn (z : (ℕ × List Bool × Bool) × (List Bool × List (List Bool))) := (z.1.1, z.2.1, z.2.2)
  have hqInPoly : ComputableInPolyTime qIn encZ encLoRStageInput := by
    dsimp only [qIn, encZ, encLoRStageInput, encLoRLoopState]; fun_prop
  obtain ⟨cq, dq, hqComp⟩ := computableInPolyTime_exists_timeAndSpace hqInPoly
  obtain ⟨cT, dT, htail⟩ := computesInTimeOn_lorStepTail hencrypt
  obtain ⟨c₀, hbind1⟩ := ComputesInTimeOn.bind_with (input := encZ)
  let D := max 1 (max dq dT)
  refine ⟨c₀ * 10 + 4 * cq * 10 ^ dq + cT * 22 ^ dT + 14, D, fun adversary TQ hTQ => ?_⟩
  let Q (z : (ℕ × List Bool × Bool) × (List Bool × List (List Bool))) :=
    mono2D (fun _ => TQ) 0 (encLoRStageInput (qIn z)).length
  let B (z : (ℕ × List Bool × Bool) × (List Bool × List (List Bool))) :=
    z.1.1 + z.1.2.1.length + z.2.1.length + (encList encBits z.2.2).length + Q z + 1
  have hB : ∀ z, (encZ z).length + 1 ≤ 10 * B z := fun z => by
    have h0 := encLoRZ_len_le z
    dsimp only [encZ, B]; omega
  have hq : ComputesInTimeOn encZ (encChoiceOut encMsg)
      (fun z => 2 * cq * 10 ^ dq * B z ^ D + Q z + 4)
      (fun z => adversary.query z.1.1 z.2.1 z.2.2) := by
    refine (hTQ.preprocess hqComp).mono fun z => ?_
    have hq1 := mul_pow_le_lin (c := 2 * cq) (d := dq) (D := D)
      (show 1 ≤ B z by dsimp only [B]; omega) (by omega) (hB z)
    have hq2 := le_mono2D (fun _ => TQ) 0 (encLoRStageInput (qIn z)).length
    rw [show 2 * (cq * ((encZ z).length + 1) ^ dq) =
        2 * cq * ((encZ z).length + 1) ^ dq by ring]
    exact Nat.add_le_add (Nat.add_le_add hq1 hq2) le_rfl
  have hcomp := hbind1 hq (second := fun z ch => do
      let ct ← encrypt z.1.1 z.1.2.1
        (if z.1.2.2 then ChoiceOut.msg₁ ch else ChoiceOut.msg₀ ch)
      pure (ChoiceOut.state ch, ct :: z.2.2))
    htail (t₂' := fun z => cT * 22 ^ dT * B z ^ D) fun z ch hchSup => by
      have hchL : (encChoiceOut encMsg ch).length ≤ Q z :=
        (hTQ.length_le (qIn z) hchSup).trans (le_mono2D (fun _ => TQ) 0 _)
      have hzc : (encZC (z, ch)).length + 1 ≤ 22 * B z := by
        have h0 : (encZC (z, ch)).length ≤
            2 * (encZ z).length + (encChoiceOut encMsg ch).length + 1 := by
          dsimp only [encZC]; enc_len
        have := hB z; dsimp only [B] at *; omega
      exact mul_pow_le_lin (c := cT) (d := dT) (D := D) (Nat.succ_pos _) (by omega) hzc
  exact (hcomp.mono fun z => lorStep_finish_le (by dsimp only [B]; omega) (by omega)
    (hB z)).congr fun z => rfl

private theorem lorRunConst_step_le {Msg : Type}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} (ctLen : ℕ → ℕ → ℕ)
    (hctLen : ∀ κ pk msg ct, ct ∈ (ProbComp.eval (encrypt κ pk msg)).support →
      ct.length ≤ ctLen κ pk.length)
    {q i : ℕ} (hiq : i < q) {adversary : LoRAdversaryOf Msg} {TQ stGrow : ℕ → ℕ}
    (hstGrow : ∀ κ st tr ch, ch ∈ (ProbComp.eval (adversary.query κ st tr)).support →
      (ChoiceOut.state ch).length ≤ st.length + stGrow κ)
    {z : (ℕ × List Bool × Bool) × (List Bool × List (List Bool))}
    {ls : List Bool × List (List Bool)}
    (hls : ls ∈ (ProbComp.eval (lorRun encrypt adversary z.1.1 z.1.2.1 z.1.2.2 i z.2)).support)
    {cd dd cS dS D : ℕ} (hdD : dd ≤ D) (hsD : dS ≤ D) :
    let stage := 2 * z.1.1 + 2 * (z.2.1.length + q * stGrow z.1.1) +
      (encList encBits z.2.2).length + q * (2 * ctLen z.1.1 z.1.2.1.length + 1) + 4
    let Q := mono2D (fun _ => TQ) 0 stage
    let B := z.1.1 + z.1.2.1.length + z.2.1.length + (encList encBits z.2.2).length +
      q * stGrow z.1.1 + q * (2 * ctLen z.1.1 z.1.2.1.length + 1) + Q + 1
    let encZ := encProd (encProd encUnary (encProd encBits encBool)) encLoRLoopState
    2 * (cd * ((encProd encZ encLoRLoopState (z, ls)).length + 1) ^ dd) +
      (cS * (z.1.1 + z.1.2.1.length + ls.1.length + (encList encBits ls.2).length +
        mono2D (fun _ => TQ) 0 (encLoRStageInput (z.1.1, ls.1, ls.2)).length + 1) ^ dS +
        2 * mono2D (fun _ => TQ) 0 (encLoRStageInput (z.1.1, ls.1, ls.2)).length) + 4 ≤
      (2 * cd * 25 ^ dd + cS + 4) * B ^ D + 2 * Q := by
  intro stage Q B encZ
  obtain ⟨hs1, hs2⟩ := inv_lorRunConst ctLen hctLen hstGrow i ls hls
  have h1 : 1 ≤ B := by dsimp only [B]; omega
  have hst1 : ls.1.length ≤ z.2.1.length + q * stGrow z.1.1 :=
    hs1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have hst2 : (encList encBits ls.2).length ≤
      (encList encBits z.2.2).length + q * (2 * ctLen z.1.1 z.1.2.1.length + 1) :=
    hs2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have hsl : (encLoRStageInput (z.1.1, ls.1, ls.2)).length ≤ stage :=
    encLoRStage_len_le z ls hst1 hst2
  have hQl : mono2D (fun _ => TQ) 0 (encLoRStageInput (z.1.1, ls.1, ls.2)).length ≤ Q :=
    mono2D_mono (fun _ => TQ) (le_rfl : 0 ≤ 0) hsl
  have hBz : z.1.1 + z.1.2.1.length + ls.1.length + (encList encBits ls.2).length +
      mono2D (fun _ => TQ) 0 (encLoRStageInput (z.1.1, ls.1, ls.2)).length + 1 ≤ B := by
    dsimp only [B]; omega
  have hP : (encProd encZ encLoRLoopState (z, ls)).length + 1 ≤ 25 * B :=
    encLoRZPair_len_le Q z ls hst1 hst2
  have htd := mul_pow_le_lin (c := cd) (d := dd) (D := D) h1 hdD hP
  have hstB : cS * (z.1.1 + z.1.2.1.length + ls.1.length + (encList encBits ls.2).length +
      mono2D (fun _ => TQ) 0 (encLoRStageInput (z.1.1, ls.1, ls.2)).length + 1) ^ dS ≤
      cS * B ^ D := by
    simpa using mul_pow_le_lin (c := cS) (d := dS) (D := D) h1 hsD (hBz.trans_eq (one_mul B).symm)
  have h4 : 4 ≤ 4 * B ^ D := by simpa using Nat.mul_le_mul_left 4 (Nat.one_le_pow D _ h1)
  calc 2 * (cd * ((encProd encZ encLoRLoopState (z, ls)).length + 1) ^ dd) +
        (cS * (z.1.1 + z.1.2.1.length + ls.1.length + (encList encBits ls.2).length +
          mono2D (fun _ => TQ) 0 (encLoRStageInput (z.1.1, ls.1, ls.2)).length + 1) ^ dS +
          2 * mono2D (fun _ => TQ) 0 (encLoRStageInput (z.1.1, ls.1, ls.2)).length) + 4
      ≤ 2 * (cd * 25 ^ dd * B ^ D) + (cS * B ^ D + 2 * Q) + 4 * B ^ D := by omega
    _ = (2 * cd * 25 ^ dd + cS + 4) * B ^ D + 2 * Q := by ring

private theorem lorRunConst_succ_le {c₀ cd dd cS D i wl A B Q : ℕ}
    (h1 : 1 ≤ B) (hD : 1 ≤ D) (hw : wl ≤ 10 * B) :
    let K := (c₀ * 10 + 2 * cd * 25 ^ dd + cS + 8) * B ^ D + 2 * Q
    c₀ * wl + 2 * (2 ^ i * A + (2 ^ i - 1) * K) +
      ((2 * cd * 25 ^ dd + cS + 4) * B ^ D + 2 * Q) + 4 ≤
      2 ^ (i + 1) * A + (2 ^ (i + 1) - 1) * K := by
  intro K
  have hc0 : c₀ * wl ≤ c₀ * 10 * B ^ D := by
    simpa using mul_pow_le_lin (c := c₀) (d := 1) (D := D) h1 hD hw
  have h4 : 4 ≤ 4 * B ^ D := by simpa using Nat.mul_le_mul_left 4 (Nat.one_le_pow D _ h1)
  have hp2 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by omega)
  have hpowS : 2 ^ (i + 1) = 2 * 2 ^ i := Nat.pow_succ'
  have hsub : 2 * (2 ^ i - 1) + 1 = 2 ^ (i + 1) - 1 := by omega
  have hK' : c₀ * wl + ((2 * cd * 25 ^ dd + cS + 4) * B ^ D + 2 * Q) + 4 ≤ K := by
    calc c₀ * wl + ((2 * cd * 25 ^ dd + cS + 4) * B ^ D + 2 * Q) + 4
        ≤ c₀ * 10 * B ^ D + ((2 * cd * 25 ^ dd + cS + 4) * B ^ D + 2 * Q) + 4 * B ^ D := by
          omega
      _ = K := by dsimp only [K]; ring
  calc c₀ * wl + 2 * (2 ^ i * A + (2 ^ i - 1) * K) +
        ((2 * cd * 25 ^ dd + cS + 4) * B ^ D + 2 * Q) + 4
      = 2 * 2 ^ i * A + 2 * (2 ^ i - 1) * K +
          (c₀ * wl + ((2 * cd * 25 ^ dd + cS + 4) * B ^ D + 2 * Q) + 4) := by ring
    _ ≤ 2 ^ (i + 1) * A + 2 * (2 ^ i - 1) * K + K := by
        rw [← hpowS]; exact Nat.add_le_add_left hK' _
    _ = 2 ^ (i + 1) * A + (2 * (2 ^ i - 1) + 1) * K := by ring
    _ = 2 ^ (i + 1) * A + (2 ^ (i + 1) - 1) * K := by rw [hsub]

private theorem lorRunConst_finish {i A K C B D Q : ℕ} (hle : A + K ≤ C * B ^ D + 2 * Q) :
    2 ^ i * A + (2 ^ i - 1) * K ≤ 2 ^ i * (C * B ^ D + 2 * Q) := by
  have hsub := Nat.sub_le (2 ^ i) 1
  calc 2 ^ i * A + (2 ^ i - 1) * K ≤ 2 ^ i * A + 2 ^ i * K :=
        Nat.add_le_add_left (Nat.mul_le_mul_right K hsub) _
    _ = 2 ^ i * (A + K) := by ring
    _ ≤ 2 ^ i * (C * B ^ D + 2 * Q) := Nat.mul_le_mul_left _ hle

private theorem computesInTimeOn_lorRunConst {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} (ctLen : ℕ → ℕ → ℕ)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨κ, pk, msg⟩ => encrypt κ pk msg))
    (hctLen : ∀ κ pk msg ct, ct ∈ (ProbComp.eval (encrypt κ pk msg)).support →
      ct.length ≤ ctLen κ pk.length) :
    ∃ C D : ℕ, ∀ (q : ℕ) (adversary : LoRAdversaryOf Msg) (TQ stGrow : ℕ → ℕ),
      ComputesInTimeOn encLoRStageInput (encChoiceOut encMsg)
        (fun p => TQ (encLoRStageInput p).length) (fun ⟨κ, st, tr⟩ => adversary.query κ st tr) →
      (∀ κ st tr ch, ch ∈ (ProbComp.eval (adversary.query κ st tr)).support →
        (ChoiceOut.state ch).length ≤ st.length + stGrow κ) →
      ∀ i ≤ q, ComputesInTimeOn
        (encProd (encProd encUnary (encProd encBits encBool)) encLoRLoopState) encLoRLoopState
        (fun z =>
          let stage := 2 * z.1.1 + 2 * (z.2.1.length + q * stGrow z.1.1) +
            (encList encBits z.2.2).length + q * (2 * ctLen z.1.1 z.1.2.1.length + 1) + 4
          let Q := mono2D (fun _ => TQ) 0 stage
          let B := z.1.1 + z.1.2.1.length + z.2.1.length + (encList encBits z.2.2).length +
            q * stGrow z.1.1 + q * (2 * ctLen z.1.1 z.1.2.1.length + 1) + Q + 1
          2 ^ i * (C * B ^ D + 2 * Q))
        (fun z => lorRun encrypt adversary z.1.1 z.1.2.1 z.1.2.2 i z.2) := by
  let encZ := encProd (encProd encUnary (encProd encBits encBool)) encLoRLoopState
  have hsndPoly : ComputableInPolyTime
      (fun z : (ℕ × List Bool × Bool) × (List Bool × List (List Bool)) => z.2)
      encZ encLoRLoopState := by dsimp only [encZ, encLoRLoopState]; fun_prop
  obtain ⟨cid, did, hidComp⟩ := computableInPolyTime_exists_timeAndSpace hsndPoly
  have hdropPoly : ComputableInPolyTime
      (fun p : ((ℕ × List Bool × Bool) × (List Bool × List (List Bool))) ×
        (List Bool × List (List Bool)) => (p.1.1, p.2))
      (encProd encZ encLoRLoopState) encZ := by dsimp only [encZ, encLoRLoopState]; fun_prop
  obtain ⟨cd, dd, hdComp⟩ := computableInPolyTime_exists_timeAndSpace hdropPoly
  obtain ⟨cS, dS, hstep⟩ := computesInTimeOn_lorStep hencrypt
  obtain ⟨c₀, hbind⟩ := ComputesInTimeOn.bind_with (input := encZ)
  let D := max 1 (max did (max dd dS))
  refine ⟨cid * 10 ^ did + c₀ * 10 + 2 * cd * 25 ^ dd + cS + 8, D,
    fun q adversary TQ stGrow hTQ hstGrow i hi => ?_⟩
  let stage (z : (ℕ × List Bool × Bool) × (List Bool × List (List Bool))) :=
    2 * z.1.1 + 2 * (z.2.1.length + q * stGrow z.1.1) +
      (encList encBits z.2.2).length + q * (2 * ctLen z.1.1 z.1.2.1.length + 1) + 4
  let Q (z : (ℕ × List Bool × Bool) × (List Bool × List (List Bool))) :=
    mono2D (fun _ => TQ) 0 (stage z)
  let B (z : (ℕ × List Bool × Bool) × (List Bool × List (List Bool))) :=
    z.1.1 + z.1.2.1.length + z.2.1.length + (encList encBits z.2.2).length +
      q * stGrow z.1.1 + q * (2 * ctLen z.1.1 z.1.2.1.length + 1) + Q z + 1
  have hBlen : ∀ z, (encZ z).length + 1 ≤ 10 * B z := fun z => by
    have h0 := encLoRZ_len_le z
    dsimp only [encZ, B]; omega
  let A (z : (ℕ × List Bool × Bool) × (List Bool × List (List Bool))) := cid * 10 ^ did * B z ^ D
  let K (z : (ℕ × List Bool × Bool) × (List Bool × List (List Bool))) :=
    (c₀ * 10 + 2 * cd * 25 ^ dd + cS + 8) * B z ^ D + 2 * Q z
  have hrun : ComputesInTimeOn encZ encLoRLoopState (fun z => 2 ^ i * A z + (2 ^ i - 1) * K z)
      (fun z => lorRun encrypt adversary z.1.1 z.1.2.1 z.1.2.2 i z.2) := by
    induction i with
    | zero =>
      refine hidComp.computesInTimeOn.mono fun z => ?_
      have h1 : 1 ≤ B z := by dsimp only [B]; omega
      simpa [A] using mul_pow_le_lin (c := cid) (d := did) (D := D) h1 (by omega) (hBlen z)
    | succ i ih =>
      have hcomb := hbind (ih (Nat.le_of_succ_le hi))
        (second := fun z ls => lorStepOn (fun _ _ _ _ => true) encrypt adversary
          z.1.1 z.1.2.1 z.1.2.2 ls)
        ((hstep adversary TQ hTQ).preprocess hdComp)
        (t₂' := fun z => (2 * cd * 25 ^ dd + cS + 4) * B z ^ D + 2 * Q z) fun z ls hls =>
        lorRunConst_step_le ctLen hctLen (by omega : i < q) hstGrow hls
          (by omega) (by omega)
      refine (hcomb.mono fun z => ?_).congr fun z => rfl
      exact lorRunConst_succ_le (by dsimp only [B]; omega) (by omega) (hBlen z)
  exact hrun.mono fun z => lorRunConst_finish
    (Nat.le_of_eq (by dsimp only [A, K, Q, B, stage]; ring))

private theorem lorRunAndGuess_step_le {Msg : Type}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} (ctLen : ℕ → ℕ → ℕ)
    (hctLen : ∀ κ pk msg ct, ct ∈ (ProbComp.eval (encrypt κ pk msg)).support →
      ct.length ≤ ctLen κ pk.length)
    {q : ℕ} {adversary : LoRAdversaryOf Msg} {TQ TG stGrow : ℕ → ℕ}
    (hstGrow : ∀ κ st tr ch, ch ∈ (ProbComp.eval (adversary.query κ st tr)).support →
      (ChoiceOut.state ch).length ≤ st.length + stGrow κ)
    {z : (ℕ × List Bool × Bool) × (List Bool × List (List Bool))}
    {ls : List Bool × List (List Bool)}
    (hls : ls ∈ (ProbComp.eval (lorRun encrypt adversary z.1.1 z.1.2.1 z.1.2.2 q z.2)).support)
    {cg dg D : ℕ} (hgD : dg ≤ D) :
    let stage := 2 * z.1.1 + 2 * (z.2.1.length + q * stGrow z.1.1) +
      (encList encBits z.2.2).length + q * (2 * ctLen z.1.1 z.1.2.1.length + 1) + 4
    let Q := mono2D (fun _ => TQ) 0 stage
    let B := z.1.1 + z.1.2.1.length + z.2.1.length + (encList encBits z.2.2).length +
      q * stGrow z.1.1 + q * (2 * ctLen z.1.1 z.1.2.1.length + 1) + Q + 1
    let encZ := encProd (encProd encUnary (encProd encBits encBool)) encLoRLoopState
    2 * (cg * ((encProd encZ encLoRLoopState (z, ls)).length + 1) ^ dg) +
      TG (encLoRStageInput (z.1.1, ls.1, ls.2)).length + 4 ≤
      (2 * cg * 25 ^ dg + 4) * B ^ D + mono2D (fun _ => TG) 0 stage := by
  intro stage Q B encZ
  obtain ⟨hs1, hs2⟩ := inv_lorRunConst ctLen hctLen hstGrow q ls hls
  have h1 : 1 ≤ B := by dsimp only [B]; omega
  have hsl : (encLoRStageInput (z.1.1, ls.1, ls.2)).length ≤ stage :=
    encLoRStage_len_le z ls hs1 hs2
  have hP : (encProd encZ encLoRLoopState (z, ls)).length + 1 ≤ 25 * B :=
    encLoRZPair_len_le Q z ls hs1 hs2
  have htg := mul_pow_le_lin (c := cg) (d := dg) (D := D) h1 hgD hP
  have hG := le_trans (le_mono2D (fun _ => TG) 0 _)
    (mono2D_mono (fun _ => TG) (le_rfl : 0 ≤ 0) hsl)
  have h4 : 4 ≤ 4 * B ^ D := by simpa using Nat.mul_le_mul_left 4 (Nat.one_le_pow D _ h1)
  calc 2 * (cg * ((encProd encZ encLoRLoopState (z, ls)).length + 1) ^ dg) +
        TG (encLoRStageInput (z.1.1, ls.1, ls.2)).length + 4
      ≤ 2 * (cg * 25 ^ dg * B ^ D) + mono2D (fun _ => TG) 0 stage + 4 * B ^ D := by omega
    _ = (2 * cg * 25 ^ dg + 4) * B ^ D + mono2D (fun _ => TG) 0 stage := by ring

private theorem lorRunAndGuess_finish_le {c₀ cg dg cR dR D q zl B Q G : ℕ}
    (h1 : 1 ≤ B) (hD : 1 ≤ D) (hrD : dR ≤ D) (hzl : zl ≤ 10 * B) :
    c₀ * zl + 2 * (2 ^ q * (cR * B ^ dR + 2 * Q)) + ((2 * cg * 25 ^ dg + 4) * B ^ D + G) + 4 ≤
      2 ^ (q + 1) * ((c₀ * 10 + 2 * cg * 25 ^ dg + cR + 8) * B ^ D + 2 * Q) + G := by
  have hp2 := Nat.one_le_pow (q + 1) 2 (by omega)
  have hc0 : c₀ * zl ≤ c₀ * 10 * B ^ D * 2 ^ (q + 1) := by
    have hm : c₀ * zl ≤ c₀ * 10 * B ^ D := by
      simpa using mul_pow_le_lin (c := c₀) (d := 1) (D := D) h1 hD hzl
    exact hm.trans (Nat.le_mul_of_pos_right _ hp2)
  have h2R : 2 * (2 ^ q * (cR * B ^ dR + 2 * Q)) ≤ 2 ^ (q + 1) * (cR * B ^ D + 2 * Q) := by
    have hcR : cR * B ^ dR ≤ cR * B ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 hrD)
    rw [show 2 * (2 ^ q * (cR * B ^ dR + 2 * Q)) =
        2 ^ (q + 1) * (cR * B ^ dR + 2 * Q) by rw [Nat.pow_succ']; ring]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hcR _)
  have hcg := Nat.le_mul_of_pos_right ((2 * cg * 25 ^ dg + 4) * B ^ D) hp2
  have h4 : 4 ≤ 4 * B ^ D * 2 ^ (q + 1) := by
    have h4B : 4 ≤ 4 * B ^ D := by simpa using Nat.mul_le_mul_left 4 (Nat.one_le_pow D _ h1)
    exact h4B.trans (Nat.le_mul_of_pos_right _ hp2)
  calc c₀ * zl + 2 * (2 ^ q * (cR * B ^ dR + 2 * Q)) +
        ((2 * cg * 25 ^ dg + 4) * B ^ D + G) + 4
      ≤ c₀ * 10 * B ^ D * 2 ^ (q + 1) + 2 ^ (q + 1) * (cR * B ^ D + 2 * Q) +
          ((2 * cg * 25 ^ dg + 4) * B ^ D * 2 ^ (q + 1) + G) + 4 * B ^ D * 2 ^ (q + 1) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc0 h2R) (Nat.add_le_add hcg le_rfl)) h4
    _ = 2 ^ (q + 1) * ((c₀ * 10 + 2 * cg * 25 ^ dg + cR + 8) * B ^ D + 2 * Q) + G := by ring

private theorem computesInTimeOn_lorRunAndGuess {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} (ctLen : ℕ → ℕ → ℕ)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨κ, pk, msg⟩ => encrypt κ pk msg))
    (hctLen : ∀ κ pk msg ct, ct ∈ (ProbComp.eval (encrypt κ pk msg)).support →
      ct.length ≤ ctLen κ pk.length) :
    ∃ C D : ℕ, ∀ (q : ℕ) (adversary : LoRAdversaryOf Msg) (TQ TG stGrow : ℕ → ℕ),
      ComputesInTimeOn encLoRStageInput (encChoiceOut encMsg)
        (fun p => TQ (encLoRStageInput p).length) (fun ⟨κ, st, tr⟩ => adversary.query κ st tr) →
      ComputesInTimeOn encLoRStageInput encBool
        (fun p => TG (encLoRStageInput p).length) (fun ⟨κ, st, tr⟩ => adversary.guess κ st tr) →
      (∀ κ st tr ch, ch ∈ (ProbComp.eval (adversary.query κ st tr)).support →
        (ChoiceOut.state ch).length ≤ st.length + stGrow κ) →
      ComputesInTimeOn
        (encProd (encProd encUnary (encProd encBits encBool)) encLoRLoopState) encBool
        (fun z =>
          let stage := 2 * z.1.1 + 2 * (z.2.1.length + q * stGrow z.1.1) +
            (encList encBits z.2.2).length + q * (2 * ctLen z.1.1 z.1.2.1.length + 1) + 4
          let Q := mono2D (fun _ => TQ) 0 stage
          let G := mono2D (fun _ => TG) 0 stage
          let B := z.1.1 + z.1.2.1.length + z.2.1.length + (encList encBits z.2.2).length +
            q * stGrow z.1.1 + q * (2 * ctLen z.1.1 z.1.2.1.length + 1) + Q + 1
          2 ^ (q + 1) * (C * B ^ D + 2 * Q) + G)
        (fun z => do
          let final ← lorRun encrypt adversary z.1.1 z.1.2.1 z.1.2.2 q z.2
          adversary.guess z.1.1 final.1 final.2) := by
  let encZ := encProd (encProd encUnary (encProd encBits encBool)) encLoRLoopState
  have hguessInPoly : ComputableInPolyTime
      (fun w : ((ℕ × List Bool × Bool) × (List Bool × List (List Bool))) ×
        (List Bool × List (List Bool)) => (w.1.1.1, w.2.1, w.2.2))
      (encProd encZ encLoRLoopState) encLoRStageInput := by
    dsimp only [encZ, encLoRStageInput, encLoRLoopState]; fun_prop
  obtain ⟨cg, dg, hgComp⟩ := computableInPolyTime_exists_timeAndSpace hguessInPoly
  obtain ⟨cR, dR, hrun⟩ := computesInTimeOn_lorRunConst ctLen hencrypt hctLen
  obtain ⟨c₀, hbind⟩ := ComputesInTimeOn.bind_with (input := encZ)
  let D := max 1 (max dg dR)
  refine ⟨c₀ * 10 + 2 * cg * 25 ^ dg + cR + 8, D,
    fun q adversary TQ TG stGrow hTQ hTG hstGrow => ?_⟩
  let stage (z : (ℕ × List Bool × Bool) × (List Bool × List (List Bool))) :=
    2 * z.1.1 + 2 * (z.2.1.length + q * stGrow z.1.1) +
      (encList encBits z.2.2).length + q * (2 * ctLen z.1.1 z.1.2.1.length + 1) + 4
  let Q (z : (ℕ × List Bool × Bool) × (List Bool × List (List Bool))) :=
    mono2D (fun _ => TQ) 0 (stage z)
  let B (z : (ℕ × List Bool × Bool) × (List Bool × List (List Bool))) :=
    z.1.1 + z.1.2.1.length + z.2.1.length + (encList encBits z.2.2).length +
      q * stGrow z.1.1 + q * (2 * ctLen z.1.1 z.1.2.1.length + 1) + Q z + 1
  have hBlen : ∀ z, (encZ z).length + 1 ≤ 10 * B z := fun z => by
    have h0 := encLoRZ_len_le z
    dsimp only [encZ, B]; omega
  have hcomb := hbind (hrun q adversary TQ stGrow hTQ hstGrow q le_rfl)
    (second := fun z ls => adversary.guess z.1.1 ls.1 ls.2) (hTG.preprocess hgComp)
    (t₂' := fun z => (2 * cg * 25 ^ dg + 4) * B z ^ D + mono2D (fun _ => TG) 0 (stage z))
    fun z ls hls => lorRunAndGuess_step_le ctLen hctLen hstGrow hls (by omega)
  refine hcomb.mono fun z => ?_
  exact lorRunAndGuess_finish_le (show 1 ≤ B z by dsimp only [B]; omega) (by omega) (by omega)
    (hBlen z)

private theorem lorFixed_step_le {Msg : Type}
    (ctLen : ℕ → ℕ → ℕ) {q : ℕ} {adversary : LoRAdversaryOf Msg}
    {TS : ℕ → ℕ → ℕ} {TQ TG stGrow : ℕ → ℕ}
    (hTS : ComputesInTime encBits TS adversary.start)
    {cw dw cRG dRG D : ℕ} (hwD : dw ≤ D) (hrgD : dRG ≤ D)
    {x : ℕ × List Bool × Bool} {st₀ : List Bool}
    (hst₀ : st₀ ∈ (ProbComp.eval (adversary.start x.1 x.2.1)).support) :
    let encX := encProd encUnary (encProd encBits encBool)
    let S := mono2D TS x.1 x.2.1.length
    let stage := 2 * x.1 + 2 * (S + q * stGrow x.1) + q * (2 * ctLen x.1 x.2.1.length + 1) + 4
    let Q := mono2D (fun _ => TQ) 0 stage
    let G := mono2D (fun _ => TG) 0 stage
    let B := x.1 + x.2.1.length + S + q * stGrow x.1 + q * (2 * ctLen x.1 x.2.1.length + 1) + Q + 1
    let stage' := 2 * x.1 + 2 * (st₀.length + q * stGrow x.1) +
      (encList encBits ([] : List (List Bool))).length + q * (2 * ctLen x.1 x.2.1.length + 1) + 4
    let Q' := mono2D (fun _ => TQ) 0 stage'
    let B' := x.1 + x.2.1.length + st₀.length +
      (encList encBits ([] : List (List Bool))).length +
      q * stGrow x.1 + q * (2 * ctLen x.1 x.2.1.length + 1) + Q' + 1
    2 * (cw * ((encProd encX encBits (x, st₀)).length + 1) ^ dw) +
        (2 ^ (q + 1) * (cRG * B' ^ dRG + 2 * Q') + mono2D (fun _ => TG) 0 stage') + 4 ≤
      (2 * cw * 17 ^ dw + cRG + 4) * 2 ^ (q + 1) * B ^ D + 2 ^ (q + 1) * (2 * Q) + G := by
  intro encX S stage Q G B stage' Q' B'
  have hst0 : st₀.length ≤ S :=
    (hTS.on.length_le (x.1, x.2.1) hst₀).trans (le_mono2D TS x.1 x.2.1.length)
  have h1 : 1 ≤ B := by dsimp only [B]; omega
  have hXlen : (encX x).length + 1 ≤ 8 * B := by
    have h0 : (encX x).length ≤ 4 * x.1 + 4 * x.2.1.length + (encBool x.2.2).length + 4 := by
      dsimp only [encX]; enc_len
    have hb : (encBool x.2.2).length = 1 := by cases x.2.2 <;> rfl
    dsimp only [B]; omega
  have hP : (encProd encX encBits (x, st₀)).length + 1 ≤ 17 * B := by
    have : (encProd encX encBits (x, st₀)).length ≤ 2 * (encX x).length + st₀.length + 1 := by
      enc_len
    dsimp only [B] at *; omega
  have htw : 2 * (cw * ((encProd encX encBits (x, st₀)).length + 1) ^ dw) ≤
      2 * cw * 17 ^ dw * 2 ^ (q + 1) * B ^ D := by
    have htw0 := Nat.mul_le_mul_left 2 (mul_pow_le_lin (c := cw) (d := dw) (D := D) h1 hwD hP)
    have htw1 : 2 * (cw * ((encProd encX encBits (x, st₀)).length + 1) ^ dw) ≤
        2 * cw * 17 ^ dw * B ^ D := by simpa only [Nat.mul_assoc] using htw0
    exact (htw1.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow (q + 1) 2 (by omega)))).trans_eq
      (by ring)
  have hstL : stage' ≤ stage := by
    dsimp only [stage', stage]; simp only [encList_nil, List.length_nil]; omega
  have hQQ : Q' ≤ Q := mono2D_mono (fun _ => TQ) (le_rfl : 0 ≤ 0) hstL
  have hQ : 2 ^ (q + 1) * (2 * Q') ≤ 2 ^ (q + 1) * (2 * Q) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hQQ)
  have hG : mono2D (fun _ => TG) 0 stage' ≤ G :=
    mono2D_mono (fun _ => TG) (le_rfl : 0 ≤ 0) hstL
  have hBc : 2 ^ (q + 1) * (cRG * B' ^ dRG) ≤ cRG * 2 ^ (q + 1) * B ^ D := by
    have hB' : B' ≤ 1 * B := by
      dsimp only [B', B]; simp only [encList_nil, List.length_nil]; omega
    have h0 : cRG * B' ^ dRG ≤ cRG * B ^ D := by
      simpa using mul_pow_le_lin (c := cRG) (d := dRG) (D := D) h1 hrgD hB'
    calc 2 ^ (q + 1) * (cRG * B' ^ dRG) ≤ 2 ^ (q + 1) * (cRG * B ^ D) :=
          Nat.mul_le_mul_left _ h0
      _ = cRG * 2 ^ (q + 1) * B ^ D := by ring
  have h4 : 4 ≤ 4 * 2 ^ (q + 1) * B ^ D := by
    have h4p : 4 ≤ 4 * 2 ^ (q + 1) :=
      Nat.le_mul_of_pos_right 4 (Nat.one_le_pow (q + 1) 2 (by omega))
    have h4B := h4p.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow D _ h1))
    simpa only [Nat.mul_assoc] using h4B
  calc 2 * (cw * ((encProd encX encBits (x, st₀)).length + 1) ^ dw) +
        (2 ^ (q + 1) * (cRG * B' ^ dRG + 2 * Q') + mono2D (fun _ => TG) 0 stage') + 4
      = 2 * (cw * ((encProd encX encBits (x, st₀)).length + 1) ^ dw) +
          2 ^ (q + 1) * (cRG * B' ^ dRG) + 2 ^ (q + 1) * (2 * Q') +
          mono2D (fun _ => TG) 0 stage' + 4 := by ring
    _ ≤ 2 * cw * 17 ^ dw * 2 ^ (q + 1) * B ^ D + cRG * 2 ^ (q + 1) * B ^ D +
          2 ^ (q + 1) * (2 * Q) + G + 4 * 2 ^ (q + 1) * B ^ D := by omega
    _ = (2 * cw * 17 ^ dw + cRG + 4) * 2 ^ (q + 1) * B ^ D + 2 ^ (q + 1) * (2 * Q) + G := by ring

private theorem lorFixed_finish_le {c₁ cs ds cw dw cRG D q xl S B Q G : ℕ}
    (h1 : 1 ≤ B) (hD : 1 ≤ D) (hxl : xl ≤ 8 * B) (hS : S ≤ B) :
    c₁ * xl + 2 * (2 * cs * 8 ^ ds * B ^ D + S + 4) +
        ((2 * cw * 17 ^ dw + cRG + 4) * 2 ^ (q + 1) * B ^ D + 2 ^ (q + 1) * (2 * Q) + G) + 4 ≤
      2 ^ (q + 1) * ((c₁ * 8 + 4 * cs * 8 ^ ds + 2 * cw * 17 ^ dw + cRG + 18) * B ^ D +
        2 * Q) + G := by
  have hp2 := Nat.one_le_pow (q + 1) 2 (by omega)
  have hc1 : c₁ * xl ≤ c₁ * 8 * 2 ^ (q + 1) * B ^ D := by
    have hm : c₁ * xl ≤ c₁ * 8 * B ^ D := by
      simpa using mul_pow_le_lin (c := c₁) (d := 1) (D := D) h1 hD hxl
    exact (hm.trans (Nat.le_mul_of_pos_right _ hp2)).trans_eq (by ring)
  have hS' : 2 * S ≤ 2 * 2 ^ (q + 1) * B ^ D := by
    have hSB : S ≤ B ^ D := hS.trans (Nat.le_self_pow (Nat.ne_of_gt hD) B)
    exact ((Nat.mul_le_mul_left 2 hSB).trans (Nat.le_mul_of_pos_right _ hp2)).trans_eq (by ring)
  have h12 : 12 ≤ 12 * 2 ^ (q + 1) * B ^ D := by
    have h12p : 12 ≤ 12 * 2 ^ (q + 1) := Nat.le_mul_of_pos_right 12 hp2
    have h12B := h12p.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow D _ h1))
    simpa only [Nat.mul_assoc] using h12B
  have hst := Nat.le_mul_of_pos_right (4 * cs * 8 ^ ds * B ^ D) hp2
  calc c₁ * xl + 2 * (2 * cs * 8 ^ ds * B ^ D + S + 4) +
        ((2 * cw * 17 ^ dw + cRG + 4) * 2 ^ (q + 1) * B ^ D + 2 ^ (q + 1) * (2 * Q) + G) + 4
      = c₁ * xl + (4 * cs * 8 ^ ds * B ^ D + 2 * S) +
          ((2 * cw * 17 ^ dw + cRG + 4) * 2 ^ (q + 1) * B ^ D + 2 ^ (q + 1) * (2 * Q) + G) +
          12 := by ring
    _ ≤ c₁ * 8 * 2 ^ (q + 1) * B ^ D +
          (4 * cs * 8 ^ ds * B ^ D * 2 ^ (q + 1) + 2 * 2 ^ (q + 1) * B ^ D) +
          ((2 * cw * 17 ^ dw + cRG + 4) * 2 ^ (q + 1) * B ^ D + 2 ^ (q + 1) * (2 * Q) + G) +
          12 * 2 ^ (q + 1) * B ^ D := by omega
    _ = 2 ^ (q + 1) * ((c₁ * 8 + 4 * cs * 8 ^ ds + 2 * cw * 17 ^ dw + cRG + 18) * B ^ D +
          2 * Q) + G := by ring

private theorem computesInTimeOn_lorFixed {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} (ctLen : ℕ → ℕ → ℕ)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨κ, pk, msg⟩ => encrypt κ pk msg))
    (hctLen : ∀ κ pk msg ct, ct ∈ (ProbComp.eval (encrypt κ pk msg)).support →
      ct.length ≤ ctLen κ pk.length) :
    ∃ C D : ℕ, ∀ (q : ℕ) (adversary : LoRAdversaryOf Msg) (TS : ℕ → ℕ → ℕ)
      (TQ TG stGrow : ℕ → ℕ),
      ComputesInTime encBits TS adversary.start →
      ComputesInTimeOn encLoRStageInput (encChoiceOut encMsg)
        (fun p => TQ (encLoRStageInput p).length) (fun ⟨κ, st, tr⟩ => adversary.query κ st tr) →
      ComputesInTimeOn encLoRStageInput encBool
        (fun p => TG (encLoRStageInput p).length) (fun ⟨κ, st, tr⟩ => adversary.guess κ st tr) →
      (∀ κ st tr ch, ch ∈ (ProbComp.eval (adversary.query κ st tr)).support →
        (ChoiceOut.state ch).length ≤ st.length + stGrow κ) →
      ComputesInTimeOn (encProd encUnary (encProd encBits encBool)) encBool
        (fun x =>
          let S := mono2D TS x.1 x.2.1.length
          let stage := 2 * x.1 + 2 * (S + q * stGrow x.1) +
            q * (2 * ctLen x.1 x.2.1.length + 1) + 4
          let Q := mono2D (fun _ => TQ) 0 stage
          let G := mono2D (fun _ => TG) 0 stage
          let B := x.1 + x.2.1.length + S + q * stGrow x.1 +
            q * (2 * ctLen x.1 x.2.1.length + 1) + Q + 1
          2 ^ (q + 1) * (C * B ^ D + 2 * Q) + G)
        (fun x => lorDistinguisher encrypt (fun _ => q) adversary x.2.2 x.1 x.2.1) := by
  let encX := encProd encUnary (encProd encBits encBool)
  let encZ := encProd encX encLoRLoopState
  have hstInPoly : ComputableInPolyTime (fun x : ℕ × List Bool × Bool => (x.1, x.2.1))
      encX (encProd encUnary encBits) := by dsimp only [encX]; fun_prop
  obtain ⟨cs, ds, hsComp⟩ := computableInPolyTime_exists_timeAndSpace hstInPoly
  have hwrapPoly : ComputableInPolyTime (fun p : (ℕ × List Bool × Bool) × List Bool =>
      (p.1, (p.2, ([] : List (List Bool))))) (encProd encX encBits) encZ := by
    dsimp only [encZ, encX, encLoRLoopState]; fun_prop
  obtain ⟨cw, dw, hwComp⟩ := computableInPolyTime_exists_timeAndSpace hwrapPoly
  obtain ⟨cRG, dRG, hRG⟩ := computesInTimeOn_lorRunAndGuess ctLen hencrypt hctLen
  obtain ⟨c₁, hbind⟩ := ComputesInTimeOn.bind_with (input := encX)
  let D := max 1 (max ds (max dw dRG))
  refine ⟨c₁ * 8 + 4 * cs * 8 ^ ds + 2 * cw * 17 ^ dw + cRG + 18, D,
    fun q adversary TS TQ TG stGrow hTS hTQ hTG hstGrow => ?_⟩
  let S (x : ℕ × List Bool × Bool) := mono2D TS x.1 x.2.1.length
  let stage (x : ℕ × List Bool × Bool) :=
    2 * x.1 + 2 * (S x + q * stGrow x.1) + q * (2 * ctLen x.1 x.2.1.length + 1) + 4
  let Q (x : ℕ × List Bool × Bool) := mono2D (fun _ => TQ) 0 (stage x)
  let B (x : ℕ × List Bool × Bool) :=
    x.1 + x.2.1.length + S x + q * stGrow x.1 + q * (2 * ctLen x.1 x.2.1.length + 1) + Q x + 1
  have hXlen : ∀ x, (encX x).length + 1 ≤ 8 * B x := fun x => by
    have h0 : (encX x).length ≤ 4 * x.1 + 4 * x.2.1.length + (encBool x.2.2).length + 4 := by
      dsimp only [encX]; enc_len
    have hb : (encBool x.2.2).length = 1 := by cases x.2.2 <;> rfl
    dsimp only [B]; omega
  have hstart : ComputesInTimeOn encX encBits
      (fun x => 2 * cs * 8 ^ ds * B x ^ D + S x + 4) (fun x => adversary.start x.1 x.2.1) := by
    refine (hTS.on.preprocess hsComp).mono fun x => ?_
    have hts := mul_pow_le_lin (c := 2 * cs) (d := ds) (D := D)
      (show 1 ≤ B x by dsimp only [B]; omega) (by omega) (hXlen x)
    have hS := le_mono2D TS x.1 x.2.1.length
    rw [show 2 * (cs * ((encX x).length + 1) ^ ds) =
        2 * cs * ((encX x).length + 1) ^ ds by ring]
    exact Nat.add_le_add (Nat.add_le_add hts hS) le_rfl
  have hcomb := hbind hstart
    (second := fun x st₀ => do
      let final ← lorRun encrypt adversary x.1 x.2.1 x.2.2 q (st₀, [])
      adversary.guess x.1 final.1 final.2)
    ((hRG q adversary TQ TG stGrow hTQ hTG hstGrow).preprocess hwComp)
    (t₂' := fun x => (2 * cw * 17 ^ dw + cRG + 4) * 2 ^ (q + 1) * B x ^ D +
      2 ^ (q + 1) * (2 * Q x) + mono2D (fun _ => TG) 0 (stage x))
    fun x st₀ hst₀ => lorFixed_step_le ctLen hTS (by omega : dw ≤ D) (by omega : dRG ≤ D) hst₀
  refine (hcomb.mono fun x =>
    lorFixed_finish_le (by dsimp only [B]; omega) (by omega) (hXlen x)
      (by dsimp only [B]; omega)).congr fun x => by
    simp [lorDistinguisher, lorDistinguisherOn, lorRunOn]

private theorem lorKey_fixed_le {cm dm cF dF D q xl B Q G : ℕ}
    (h1 : 1 ≤ B) (hmD : dm ≤ D) (hfD : dF ≤ D) (hxl : xl ≤ 8 * B) :
    2 * (cm * xl ^ dm) + (2 ^ (q + 1) * (cF * B ^ dF + 2 * Q) + G) + 4 ≤
      2 ^ (q + 1) * ((2 * cm * 8 ^ dm + cF + 4) * B ^ D + 2 * Q) + G := by
  have hp2 := Nat.one_le_pow (q + 1) 2 (by omega)
  have hpow1 := Nat.one_le_pow D _ h1
  have hcm : 2 * (cm * xl ^ dm) ≤ 2 * cm * 8 ^ dm * B ^ D * 2 ^ (q + 1) := by
    have h0 := Nat.mul_le_mul_left 2 (mul_pow_le_lin (c := cm) (d := dm) (D := D) h1 hmD hxl)
    have h0' : 2 * (cm * xl ^ dm) ≤ 2 * cm * 8 ^ dm * B ^ D := by
      simpa only [Nat.mul_assoc] using h0
    exact h0'.trans (Nat.le_mul_of_pos_right _ hp2)
  have hcF : cF * B ^ dF ≤ cF * B ^ D := Nat.mul_le_mul_left cF (Nat.pow_le_pow_right h1 hfD)
  have h4 : 4 ≤ 4 * B ^ D * 2 ^ (q + 1) := by
    have h4B : 4 ≤ 4 * B ^ D := by simpa using Nat.mul_le_mul_left 4 hpow1
    exact h4B.trans (Nat.le_mul_of_pos_right _ hp2)
  have hcFq : 2 ^ (q + 1) * (cF * B ^ dF + 2 * Q) ≤ 2 ^ (q + 1) * (cF * B ^ D + 2 * Q) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hcF _)
  calc 2 * (cm * xl ^ dm) + (2 ^ (q + 1) * (cF * B ^ dF + 2 * Q) + G) + 4
      ≤ 2 * cm * 8 ^ dm * B ^ D * 2 ^ (q + 1) +
          2 ^ (q + 1) * (cF * B ^ D + 2 * Q) + G + 4 * B ^ D * 2 ^ (q + 1) := by omega
    _ = 2 ^ (q + 1) * ((2 * cm * 8 ^ dm + cF + 4) * B ^ D + 2 * Q) + G := by ring

private theorem lorKey_step_le {c₀ cm dm cF cx dx D q xl B Q G : ℕ}
    (h1 : 1 ≤ B) (hD : 1 ≤ D) (hxl : xl ≤ 8 * B) :
    c₀ * xl + 2 * (2 ^ (q + 1) * ((2 * cm * 8 ^ dm + cF + 4) * B ^ D + 2 * Q) + G) +
        cx * 17 ^ dx * B ^ D + 4 ≤
      (c₀ * 8 + 4 * cm * 8 ^ dm + 2 * cF + cx * 17 ^ dx + 12) * 2 ^ (q + 1) * B ^ D +
        2 ^ (q + 1) * (4 * Q) + 2 * G := by
  have hp2 := Nat.one_le_pow (q + 1) 2 (by omega)
  have hc0 : c₀ * xl ≤ c₀ * 8 * 2 ^ (q + 1) * B ^ D := by
    have hm : c₀ * xl ≤ c₀ * 8 * B ^ D := by
      simpa using mul_pow_le_lin (c := c₀) (d := 1) (D := D) h1 hD hxl
    exact (hm.trans (Nat.le_mul_of_pos_right _ hp2)).trans_eq (by ring)
  have hcx := Nat.le_mul_of_pos_right (cx * 17 ^ dx * B ^ D) hp2
  have h4 : 4 ≤ 4 * 2 ^ (q + 1) * B ^ D := by
    have h4p : 4 ≤ 4 * 2 ^ (q + 1) := Nat.le_mul_of_pos_right 4 hp2
    have h4B := h4p.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow D _ h1))
    simpa only [Nat.mul_assoc] using h4B
  calc c₀ * xl + 2 * (2 ^ (q + 1) * ((2 * cm * 8 ^ dm + cF + 4) * B ^ D + 2 * Q) + G) +
        cx * 17 ^ dx * B ^ D + 4
      ≤ c₀ * 8 * 2 ^ (q + 1) * B ^ D +
          2 * (2 ^ (q + 1) * ((2 * cm * 8 ^ dm + cF + 4) * B ^ D + 2 * Q) + G) +
          cx * 17 ^ dx * B ^ D * 2 ^ (q + 1) + 4 * 2 ^ (q + 1) * B ^ D := by omega
    _ = (c₀ * 8 + 4 * cm * 8 ^ dm + 2 * cF + cx * 17 ^ dx + 12) * 2 ^ (q + 1) * B ^ D +
          2 ^ (q + 1) * (4 * Q) + 2 * G := by ring

private theorem lorKey_finish_le {c₁ c₀ cm dm cF cx dx D q wl B Q G : ℕ}
    (h1 : 1 ≤ B) (hD : 1 ≤ D) (hwl : wl ≤ 3 * B) :
    c₁ * wl + 2 * 1 +
        ((c₀ * 8 + 4 * cm * 8 ^ dm + 2 * cF + cx * 17 ^ dx + 12) * 2 ^ (q + 1) * B ^ D +
          2 ^ (q + 1) * (4 * Q) + 2 * G) + 4 ≤
      2 ^ (q + 1) *
          ((c₁ * 3 + c₀ * 8 + 4 * cm * 8 ^ dm + 2 * cF + cx * 17 ^ dx + 18) * B ^ D + 4 * Q) +
        2 * G := by
  have hp2 := Nat.one_le_pow (q + 1) 2 (by omega)
  have hc1 : c₁ * wl ≤ c₁ * 3 * 2 ^ (q + 1) * B ^ D := by
    have hm : c₁ * wl ≤ c₁ * 3 * B ^ D := by
      simpa using mul_pow_le_lin (c := c₁) (d := 1) (D := D) h1 hD hwl
    exact (hm.trans (Nat.le_mul_of_pos_right _ hp2)).trans_eq (by ring)
  have h6 : 6 ≤ 6 * 2 ^ (q + 1) * B ^ D := by
    have h6p : 6 ≤ 6 * 2 ^ (q + 1) := Nat.le_mul_of_pos_right 6 hp2
    have h6B := h6p.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow D _ h1))
    simpa only [Nat.mul_assoc] using h6B
  calc c₁ * wl + 2 * 1 +
        ((c₀ * 8 + 4 * cm * 8 ^ dm + 2 * cF + cx * 17 ^ dx + 12) * 2 ^ (q + 1) * B ^ D +
          2 ^ (q + 1) * (4 * Q) + 2 * G) + 4
      ≤ c₁ * 3 * 2 ^ (q + 1) * B ^ D +
          ((c₀ * 8 + 4 * cm * 8 ^ dm + 2 * cF + cx * 17 ^ dx + 12) * 2 ^ (q + 1) * B ^ D +
            2 ^ (q + 1) * (4 * Q) + 2 * G) + 6 * 2 ^ (q + 1) * B ^ D := by omega
    _ = 2 ^ (q + 1) * ((c₁ * 3 + c₀ * 8 + 4 * cm * 8 ^ dm + 2 * cF + cx * 17 ^ dx + 18) *
            B ^ D + 4 * Q) + 2 * G := by ring

private theorem lorKey_encX_len_le {B : ℕ} {p : ℕ × List Bool} {b : Bool}
    (hW : (encProd encUnary encBits p).length + 1 ≤ 3 * B) :
    (encProd (encProd encUnary encBits) encBool (p, b)).length + 1 ≤ 8 * B := by
  have h0 : (encProd (encProd encUnary encBits) encBool (p, b)).length ≤
      2 * (encProd encUnary encBits p).length + (encBool b).length + 1 := by enc_len
  have hb : (encBool b).length = 1 := by cases b <;> rfl
  omega

private theorem lorKey_xor_le {cx dx D B : ℕ} {x : (ℕ × List Bool) × Bool} {g : Bool}
    (h1 : 1 ≤ B) (hxD : dx ≤ D)
    (hX : (encProd (encProd encUnary encBits) encBool x).length + 1 ≤ 8 * B) :
    cx * ((encProd (encProd (encProd encUnary encBits) encBool) encBool (x, g)).length + 1) ^ dx ≤
      cx * 17 ^ dx * B ^ D := by
  have h0 : (encProd (encProd (encProd encUnary encBits) encBool) encBool (x, g)).length ≤
      2 * (encProd (encProd encUnary encBits) encBool x).length + (encBool g).length + 1 := by
    enc_len
  have hg : (encBool g).length = 1 := by cases g <;> rfl
  have hz : (encProd (encProd (encProd encUnary encBits) encBool) encBool (x, g)).length + 1 ≤
      17 * B := by omega
  exact (mul_pow_le_lin (c := cx) (d := dx) (D := D) h1 hxD hz).trans_eq (by simp)

/-- Explicit halting-time bound for `Encryption.lorKeyDistinguisher` with constant query count `q`.
The outer constants `C, D` depend only on `encrypt`—never on `q`, `adversary`, `TS`, `TQ`, `TG`,
or `stGrow`. -/
theorem exists_computesInTime_lorKeyDistinguisherConst {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} (ctLen : ℕ → ℕ → ℕ)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨κ, pk, msg⟩ => encrypt κ pk msg))
    (hctLen : ∀ κ pk msg ct, ct ∈ (ProbComp.eval (encrypt κ pk msg)).support →
      ct.length ≤ ctLen κ pk.length) :
    ∃ C D : ℕ, ∀ (q : ℕ) (adversary : LoRAdversaryOf Msg) (TS : ℕ → ℕ → ℕ)
      (TQ TG stGrow : ℕ → ℕ),
      ComputesInTime encBits TS adversary.start →
      ComputesInTimeOn encLoRStageInput (encChoiceOut encMsg)
        (fun p => TQ (encLoRStageInput p).length) (fun ⟨κ, st, tr⟩ => adversary.query κ st tr) →
      ComputesInTimeOn encLoRStageInput encBool
        (fun p => TG (encLoRStageInput p).length) (fun ⟨κ, st, tr⟩ => adversary.guess κ st tr) →
      (∀ κ st tr ch, ch ∈ (ProbComp.eval (adversary.query κ st tr)).support →
        (ChoiceOut.state ch).length ≤ st.length + stGrow κ) →
      ComputesInTime encBool
        (fun κ pkLen =>
          let S := mono2D TS κ pkLen
          let stage := 2 * κ + 2 * (S + q * stGrow κ) + q * (2 * ctLen κ pkLen + 1) + 4
          let Q := mono2D (fun _ => TQ) 0 stage
          let G := mono2D (fun _ => TG) 0 stage
          let B := κ + pkLen + S + q * stGrow κ + q * (2 * ctLen κ pkLen + 1) + Q + 1
          2 ^ (q + 1) * (C * B ^ D + 4 * Q) + 2 * G)
        (lorKeyDistinguisher encrypt (fun _ => q) adversary) := by
  let encW := encProd encUnary encBits
  let encX := encProd encW encBool
  have hmapInPoly : ComputableInPolyTime (fun x : (ℕ × List Bool) × Bool => (x.1.1, x.1.2, x.2))
      encX (encProd encUnary (encProd encBits encBool)) := by
    dsimp only [encX, encW]; fun_prop
  obtain ⟨cm, dm, hmComp⟩ := computableInPolyTime_exists_timeAndSpace hmapInPoly
  have hxorPoly : ComputableInPolyTime (fun z : ((ℕ × List Bool) × Bool) × Bool => z.2 ^^ z.1.2)
      (encProd encX encBool) encBool := by
    refine (ComputableInPolyTime.of_finite (encIn := encProd encBool encBool) (encOut := encBool)
      fun p : Bool × Bool => p.1 ^^ p.2).comp (g := fun z : ((ℕ × List Bool) × Bool) × Bool =>
        (z.2, z.1.2)) ?_
    dsimp only [encX, encW]; fun_prop
  obtain ⟨cx, dx, hxComp⟩ := computableInPolyTime_exists_timeAndSpace hxorPoly
  obtain ⟨cF, dF, hfixed⟩ := computesInTimeOn_lorFixed ctLen hencrypt hctLen
  obtain ⟨c₀, hmap⟩ := ComputesInTimeOn.map_with (input := encX)
  obtain ⟨c₁, hbind⟩ := ComputesInTimeOn.bind_with (input := encW)
  let D := max 1 (max dm (max dF dx))
  refine ⟨c₁ * 3 + c₀ * 8 + 4 * cm * 8 ^ dm + 2 * cF + cx * 17 ^ dx + 18, D,
    fun q adversary TS TQ TG stGrow hTS hTQ hTG hstGrow => ?_⟩
  let S (p : ℕ × List Bool) := mono2D TS p.1 p.2.length
  let stage (p : ℕ × List Bool) :=
    2 * p.1 + 2 * (S p + q * stGrow p.1) + q * (2 * ctLen p.1 p.2.length + 1) + 4
  let Q (p : ℕ × List Bool) := mono2D (fun _ => TQ) 0 (stage p)
  let G (p : ℕ × List Bool) := mono2D (fun _ => TG) 0 (stage p)
  let B (p : ℕ × List Bool) :=
    p.1 + p.2.length + S p + q * stGrow p.1 + q * (2 * ctLen p.1 p.2.length + 1) + Q p + 1
  have hW : ∀ p : ℕ × List Bool, (encW p).length + 1 ≤ 3 * B p := fun p => by
    have : (encW p).length ≤ 2 * p.1 + p.2.length + 1 := by dsimp only [encW]; enc_len
    dsimp only [B]; omega
  have hX : ∀ p b, (encX (p, b)).length + 1 ≤ 8 * B p := fun p b => lorKey_encX_len_le (hW p)
  have hfixed' : ComputesInTimeOn encX encBool
      (fun x => 2 ^ (q + 1) * ((2 * cm * 8 ^ dm + cF + 4) * B x.1 ^ D + 2 * Q x.1) + G x.1)
      (fun x => lorDistinguisher encrypt (fun _ => q) adversary x.2 x.1.1 x.1.2) :=
    ((hfixed q adversary TS TQ TG stGrow hTS hTQ hTG hstGrow).preprocess hmComp).mono fun x =>
      lorKey_fixed_le (by dsimp only [B]; omega) (by omega) (by omega) (hX x.1 x.2)
  have hstep := hmap hfixed' (f := fun x g => g ^^ x.2) hxComp
    (tf' := fun x => cx * 17 ^ dx * B x.1 ^ D) fun x g _ =>
      lorKey_xor_le (by dsimp only [B]; omega) (by omega) (hX x.1 x.2)
  have htot := hbind (ComputesInTimeOn.uniform_bool encW)
    (second := fun p bit => (fun g => g ^^ bit) <$>
      lorDistinguisher encrypt (fun _ => q) adversary bit p.1 p.2)
    hstep (t₂' := fun p => (c₀ * 8 + 4 * cm * 8 ^ dm + 2 * cF + cx * 17 ^ dx + 12) *
      2 ^ (q + 1) * B p ^ D + 2 ^ (q + 1) * (4 * Q p) + 2 * G p)
    fun p b _ => lorKey_step_le (by dsimp only [B]; omega) (by omega) (hX p b)
  refine (htot.mono fun p => lorKey_finish_le (by dsimp only [B]; omega) (by omega) (hW p)).congr
    fun p => by
      simp [lorKeyDistinguisher, lorKeyDistinguisherOn, ProbComp.eval_bind, ProbComp.eval_map,
        PMF.map, Function.comp_def]

end LoRDistinguisher

end Cslib.Crypto.Encryption
