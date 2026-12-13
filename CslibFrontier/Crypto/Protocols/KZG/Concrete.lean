/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.KZG
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete and Uniform Security for Single-Point KZG Commitments under `QSDHHard`

This module lifts the algebraic single-point extraction theorem of
`CslibFrontier.Crypto.Protocols.KZG` (`extractTrapdoor_of_equivocation`) into pointwise and
uniform strict-PPT `Cslib.Crypto.Game.Indistinguishable` reductions from single-point KZG
evaluation binding directly to the existing unilateral `q`-SDH assumption
`Cslib.Crypto.BonehBoyenSig.QSDHHard` over any `PairingGroupFamily` `P`:

1. **Unilateral single-point KZG evaluation-binding game (`KzgBindOutput`, `KzgBindAdversary`,
   `kzgEvalBindingGame`):** reuses `BonehBoyenSig.QSDHInput` so adversaries receive only the
   single-point KZG parameters `(g₀, τ • g₀, ..., τ ^ (d n) • g₀)` in `G₀` and `[τ]₁` in `G₁`
   (without bilateral higher `G₁` powers `g1Pow`), and win by outputting two accepting openings of
   distinct values at the same `(comm, point)`.
2. **Certified uniform-PPT reduction & asymptotic step (`kzgBindToQsdhAdversary`,
   `isPPT_kzgBindToQsdhAdversary`, `succProbability_kzgEvalBindingGame_le`,
   `kzgEvalBinding_indistinguishable_of_qsdhHard`):** negates the evaluation point modulo `q` and
   computes `kzgExtractTrapdoor` via `PrimeOrderGroupFamily.extractNat` and
   `PrimeOrderGroupFamily.wordSub`, proving uniform strict-PPT preservation, pointwise advantage
   dominance against `BonehBoyenSig.qsdhGame`, and uniform strict-PPT indistinguishability under
   `BonehBoyenSig.QSDHHard` for any `PolynomiallyBounded` degree schedule `d`.
3. **Non-vacuity refutations (`kzgZeroTauAttacker`, `succProbability_kzgZeroTauAttacker_ge`,
   `not_kzgEvalBinding_const_group`):** exhibits a uniform strict-PPT attacker winning
   `kzgEvalBindingGame` with probability at least `1 / P.G₀.order desc` on any fixed group
   parameter `desc`.

## Main definitions

* `Cslib.Crypto.Protocols.KZG.KzgBindWord`, `Cslib.Crypto.Protocols.KZG.encKzgBindWord`,
  `Cslib.Crypto.Protocols.KZG.KzgBindOutput`, `Cslib.Crypto.Protocols.KZG.toKzgBindWord`:
  single-point KZG evaluation-binding output records and bit-string encodings.
* `Cslib.Crypto.Protocols.KZG.KzgBindAdversary`,
  `Cslib.Crypto.Protocols.KZG.KzgBindAdversary.IsPPT`,
  `Cslib.Crypto.Protocols.KZG.isEvalEquivocation`,
  `Cslib.Crypto.Protocols.KZG.kzgEvalBindingGame`:
  unilateral single-point KZG evaluation-binding adversary interface and experiment.
* `Cslib.Crypto.Protocols.KZG.kzgBindToQsdhAdversary`: trapdoor-extractor reduction from
  single-point KZG evaluation binding to `BonehBoyenSig.qsdhGame`.

## Main results

* `Cslib.Crypto.Protocols.KZG.isPPT_kzgBindToQsdhAdversary`: uniform strict-PPT certificate for
  `kzgBindToQsdhAdversary`.
* `Cslib.Crypto.Protocols.KZG.succProbability_kzgEvalBindingGame_le`: pointwise success-probability
  dominance against `BonehBoyenSig.qsdhGame`.
* `Cslib.Crypto.Protocols.KZG.kzgEvalBinding_indistinguishable_of_qsdhHard`: uniform strict-PPT
  reduction step from single-point KZG evaluation binding to `BonehBoyenSig.QSDHHard`.
* `Cslib.Crypto.Protocols.KZG.not_kzgEvalBinding_const_group`: non-vacuity refutation on any fixed
  group parameter.

## References

* [A. Kate, G. M. Zaverucha, I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010].
-/

public section

namespace Cslib.Crypto.Protocols.KZG

open Cslib.Crypto Cslib.Crypto.BonehBoyenSig Cslib.Probability
open Turing Turing.MultiTapeTM
open scoped NNReal ENNReal

section Encodings

/-- Wire-format record for KZG evaluation-binding adversary outputs. -/
structure KzgBindWord where
  /-- Encoded commitment `comm`. -/
  comm : List Bool
  /-- Evaluation point representative `< q`. -/
  point : ℕ
  /-- First claimed evaluation representative `< q`. -/
  val₁ : ℕ
  /-- First opening proof word. -/
  proof₁ : List Bool
  /-- Second claimed evaluation representative `< q`. -/
  val₂ : ℕ
  /-- Second opening proof word. -/
  proof₂ : List Bool

/-- Bit-string encoding of `KzgBindWord`: encodes commitment, evaluation point, claimed values, and
opening proofs. -/
enc_structure encKzgBindWord : KzgBindWord where
  comm : encBits,
  point : encNat,
  val₁ : encNat,
  proof₁ : encBits,
  val₂ : encNat,
  proof₂ : encBits

/-- Typed output of a KZG single-point evaluation-binding adversary over `desc`. -/
structure KzgBindOutput (P : PairingGroupFamily) (desc : P.G₀.Desc) where
  /-- Target commitment. -/
  comm : P.G₀.Carrier desc
  /-- Target evaluation point. -/
  point : ZMod (P.G₀.order desc)
  /-- First claimed value. -/
  val₁ : ZMod (P.G₀.order desc)
  /-- First proof. -/
  proof₁ : P.G₀.Carrier desc
  /-- Second claimed value. -/
  val₂ : ZMod (P.G₀.order desc)
  /-- Second proof. -/
  proof₂ : P.G₀.Carrier desc

/-- Word projection of `KzgBindOutput`. -/
@[expose] def toKzgBindWord {P : PairingGroupFamily} (desc : P.G₀.Desc)
    (b : KzgBindOutput P desc) : KzgBindWord where
  comm := P.G₀.encode desc b.comm
  point := b.point.val
  val₁ := b.val₁.val
  proof₁ := P.G₀.encode desc b.proof₁
  val₂ := b.val₂.val
  proof₂ := P.G₀.encode desc b.proof₂

end Encodings

section Games

/-- Type of unilateral single-point KZG evaluation-binding adversaries receiving a
`BonehBoyenSig.QSDHInput P` (`[τ ^ i]₀` in `G₀` and `[τ]₁` in `G₁`, with no higher `G₁` powers). -/
abbrev KzgBindAdversary (P : PairingGroupFamily) : Type :=
  (n : ℕ) → (inp : QSDHInput P) → ProbComp (KzgBindOutput P inp.desc)

/-- A KZG evaluation-binding adversary is strict PPT when one uniform machine maps
`(1^n, QSDHInput P)` to `encKzgBindWord`. -/
@[expose] def KzgBindAdversary.IsPPT {P : PairingGroupFamily}
    (adversary : KzgBindAdversary P) : Prop :=
  IsPPTOn (encProd encUnary (encQSDHInput P)) encKzgBindWord fun x =>
    toKzgBindWord x.2.desc <$> adversary x.1 x.2

/-- Winning predicate for single-point KZG evaluation binding against trapdoor `τ`: two accepting
single-point openings of distinct values (`val₁ ≠ val₂`) for the same `(comm, point)`. -/
@[expose] def isEvalEquivocation (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ)
    (τ : ZMod (P.G₀.order desc)) (b : KzgBindOutput P desc) : Bool :=
  let srs := KZGSRS.setup P desc d τ
  decide (b.val₁ ≠ b.val₂) &&
    kzgVerifySingle srs b.comm b.point b.val₁ b.proof₁ &&
    kzgVerifySingle srs b.comm b.point b.val₂ b.proof₂

/-- The concrete unilateral single-point KZG evaluation-binding experiment: the adversary receives
only the `QSDHInput` `(desc, [g₀, …, τ ^ (d n) • g₀], τ • g₁)` without higher `G₁` powers. -/
@[expose] noncomputable def kzgEvalBindingGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (d : ℕ → ℕ) (adversary : KzgBindAdversary P) (n : ℕ) :
    Game := do
  let desc ← setup n
  let τ ← PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let inp : QSDHInput P :=
    ⟨desc, P.G₀.powerTable desc (d n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
  let out ← ProbComp.eval (adversary n inp)
  return isEvalEquivocation P desc (d n) τ out

end Games

section Reduction

/-- Word-level `q`-SDH extraction transform on a single KZG equivocation candidate: negates `point`
modulo `q` and computes `(val₂ - val₁)⁻¹ • (proof₁ - proof₂)` via `extractNat` and `wordSub`. -/
private def kzgExtractQsdhWord (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (w : KzgBindWord) : ℕ × List Bool :=
  let q := P.G₀.order desc
  let c := (q - w.point % q) % q
  let witness :=
    if w.val₁ = w.val₂ then
      P.G₀.smul (desc, 0, P.G₀.encode desc (P.G₀.generator desc))
    else
      P.G₀.smul (desc,
        PrimeOrderGroupFamily.extractNat q w.val₂ 1 w.val₁ 0,
        P.G₀.wordSub desc w.proof₁ w.proof₂)
  (c, witness)

/-- Concrete KZG-to-`q`-SDH adversary reduction mapping `KzgBindAdversary P` to
`BonehBoyenSig.QSDHAdversary P`. -/
def kzgBindToQsdhAdversary {P : PairingGroupFamily}
    (adversary : KzgBindAdversary P) : QSDHAdversary P :=
  fun n inp => (fun b => kzgExtractQsdhWord P inp.desc (toKzgBindWord inp.desc b)) <$>
    adversary n inp

private theorem computableInPolyTime_kzgExtractQsdhWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : (ℕ × QSDHInput P) × KzgBindWord =>
        kzgExtractQsdhWord P p.1.2.desc p.2)
      (encProd (encProd encUnary (encQSDHInput P)) encKzgBindWord) (encProd encNat encBits) := by
  have hc : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × KzgBindWord =>
        (P.G₀.order p.1.2.desc - p.2.point % P.G₀.order p.1.2.desc) % P.G₀.order p.1.2.desc)
      (encProd (encProd encUnary (encQSDHInput P)) encKzgBindWord) encNat := by realize_ppt
  have hw1 : ComputableInPolyTime (fun p : (ℕ × QSDHInput P) × KzgBindWord => p.2.val₁)
      (encProd (encProd encUnary (encQSDHInput P)) encKzgBindWord) encNat := by fun_prop
  have hw2 : ComputableInPolyTime (fun p : (ℕ × QSDHInput P) × KzgBindWord => p.2.val₂)
      (encProd (encProd encUnary (encQSDHInput P)) encKzgBindWord) encNat := by fun_prop
  have hzero : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × KzgBindWord =>
        P.G₀.smul (p.1.2.desc, 0,
          P.G₀.encode p.1.2.desc (P.G₀.generator p.1.2.desc)))
      (encProd (encProd encUnary (encQSDHInput P)) encKzgBindWord) encBits := by polytime
  have hext : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × KzgBindWord =>
        P.G₀.smul (p.1.2.desc,
          PrimeOrderGroupFamily.extractNat (P.G₀.order p.1.2.desc)
            p.2.val₂ 1 p.2.val₁ 0,
          P.G₀.wordSub p.1.2.desc p.2.proof₁ p.2.proof₂))
      (encProd (encProd encUnary (encQSDHInput P)) encKzgBindWord) encBits := by polytime
  have hwit : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × KzgBindWord => (kzgExtractQsdhWord P p.1.2.desc p.2).2)
      (encProd (encProd encUnary (encQSDHInput P)) encKzgBindWord) encBits :=
    (ComputableInPolyTime.ite (ComputableInPolyTime.decide_eq' hw1 hw2) hzero hext).of_enc_eq
      fun p => by simp only [kzgExtractQsdhWord, decide_eq_true_eq]
  have hpair : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × KzgBindWord =>
        ((P.G₀.order p.1.2.desc - p.2.point % P.G₀.order p.1.2.desc) % P.G₀.order p.1.2.desc,
          (kzgExtractQsdhWord P p.1.2.desc p.2).2))
      (encProd (encProd encUnary (encQSDHInput P)) encKzgBindWord) (encProd encNat encBits) := by
    fun_prop
  exact hpair

/-- Strict-PPT preservation for `kzgBindToQsdhAdversary`: mapping any uniform strict-PPT
KZG evaluation-binding adversary produces a uniform strict-PPT `QSDHAdversary`. -/
theorem isPPT_kzgBindToQsdhAdversary {P : PairingGroupFamily}
    {adversary : KzgBindAdversary P} (hA : adversary.IsPPT) :
    (kzgBindToQsdhAdversary adversary).IsPPT := by
  have hMap := hA.map_with (f := fun x w => kzgExtractQsdhWord P x.2.desc w)
    (computableInPolyTime_kzgExtractQsdhWord P)
  refine hMap.congr fun x => ?_
  simp only [kzgBindToQsdhAdversary, ProbComp.eval_map, PMF.map_comp]
  rfl

private theorem isQsdhSolution_of_equivocation {P : PairingGroupFamily}
    {desc : P.G₀.Desc} {d : ℕ} {τ : ZMod (P.G₀.order desc)} (b : KzgBindOutput P desc)
    (heq : isEvalEquivocation P desc d τ b = true) :
    let res := kzgExtractQsdhWord P desc (toKzgBindWord desc b)
    τ + (res.1 : ZMod (P.G₀.order desc)) ≠ 0 ∧
      res.2 = P.G₀.encode desc
        ((τ + (res.1 : ZMod (P.G₀.order desc)))⁻¹ • P.G₀.generator desc) := by
  have hprime := P.G₀.prime_order desc
  have : Fact (1 < P.G₀.order desc) := ⟨hprime.one_lt⟩
  have : NeZero (P.G₀.order desc) := ⟨hprime.ne_zero⟩
  simp only [isEvalEquivocation, Bool.and_eq_true, decide_eq_true_eq] at heq
  rcases heq with ⟨⟨hne, hv₁⟩, hv₂⟩
  obtain ⟨hτ, hw, _⟩ := extractTrapdoor_of_equivocation τ b.comm b.point b.val₁ b.proof₁
    b.val₂ b.proof₂ hne hv₁ hv₂
  have hc_cast : (((P.G₀.order desc - b.point.val % P.G₀.order desc) % P.G₀.order desc : ℕ) :
      ZMod (P.G₀.order desc)) = -b.point := by
    rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hprime.pos).le, ZMod.natCast_self,
      ZMod.natCast_mod, ZMod.natCast_zmod_val, zero_sub]
  have hval_ne : b.val₁.val ≠ b.val₂.val := fun h => hne (ZMod.val_injective _ h)
  have hinv : (PrimeOrderGroupFamily.extractNat (P.G₀.order desc) b.val₂.val 1 b.val₁.val 0 :
      ZMod (P.G₀.order desc)) = (b.val₂ - b.val₁)⁻¹ := by
    rw [← ZMod.val_one (P.G₀.order desc), ← ZMod.val_zero (n := P.G₀.order desc),
      PrimeOrderGroupFamily.extractNat_zmod_val (Ne.symm hne)]
    ring
  simp only [kzgExtractQsdhWord, toKzgBindWord, hval_ne, ↓reduceIte, hc_cast, ← sub_eq_add_neg]
  refine ⟨sub_ne_zero.mpr hτ, ?_⟩
  rw [P.G₀.wordSub_encode, P.G₀.smul_encode, hinv]
  exact congrArg (P.G₀.encode desc) hw

/-- Every unilateral single-point KZG evaluation-binding adversary is bounded in success probability
by `kzgBindToQsdhAdversary adversary` in `BonehBoyenSig.qsdhGame`. -/
theorem succProbability_kzgEvalBindingGame_le (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (d : ℕ → ℕ) (adversary : KzgBindAdversary P) (n : ℕ) :
    Game.succProbability (kzgEvalBindingGame P setup d adversary n) ≤
      Game.succProbability (qsdhGame P d setup (kzgBindToQsdhAdversary adversary) n) := by
  refine NNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability, Game.coe_succProbability]
  refine ENNReal.toReal_mono
    ((PMF.coe_le_one _ true).trans_lt ENNReal.one_lt_top |>.ne) ?_
  simp only [kzgEvalBindingGame, qsdhGame, kzgBindToQsdhAdversary, Bind.bind, Pure.pure,
    PMF.bind_apply, PMF.pure_apply, ProbComp.eval_map, PMF.map_apply]
  gcongr with desc τ
  classical
  let inp : QSDHInput P :=
    ⟨desc, P.G₀.powerTable desc (d n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
  let qPred (res : ℕ × List Bool) : Bool :=
    decide (τ + (res.1 : ZMod (P.G₀.order desc)) ≠ 0 ∧
      res.2 = P.G₀.encode desc ((τ + (res.1 : ZMod (P.G₀.order desc)))⁻¹ • P.G₀.generator desc))
  have h1 : (∑' b, (ProbComp.eval (adversary n inp)) b *
      @ite ℝ≥0∞ (true = isEvalEquivocation P desc (d n) τ b)
        (Classical.propDecidable _) 1 0) ≤
      ∑' b, (ProbComp.eval (adversary n inp)) b *
        if true = qPred (kzgExtractQsdhWord P desc (toKzgBindWord desc b)) then 1 else 0 := by
    gcongr with b
    rcases hb : isEvalEquivocation P desc (d n) τ b with _ | _
    · simp
    · have hq := isQsdhSolution_of_equivocation b hb
      dsimp only [inp] at hq
      simp [qPred, hq.1, hq.2]
  refine h1.trans_eq ?_
  calc _ = ∑' b, ∑' s : ℕ × List Bool,
        (if s = kzgExtractQsdhWord P desc (toKzgBindWord desc b) then
            (ProbComp.eval (adversary n inp)) b else 0) *
          if true = qPred s then 1 else 0 :=
        tsum_congr fun b => by simp only [tsum_ite_eq, ite_mul, zero_mul]
    _ = _ := by
        rw [tsum_comm]
        exact tsum_congr fun s => by
          rw [ENNReal.tsum_mul_right]
          refine congrArg₂ (· * ·) (tsum_congr fun a => by
            by_cases h : s = kzgExtractQsdhWord P desc (toKzgBindWord desc a) <;> simp [h, inp])
            (by dsimp only [qPred]; split_ifs <;> rfl)

/-- Uniform strict-PPT reduction step from unilateral single-point KZG evaluation binding to
`BonehBoyenSig.QSDHHard` for any `PolynomiallyBounded` degree schedule `d`. -/
theorem kzgEvalBinding_indistinguishable_of_qsdhHard (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (d : ℕ → ℕ) (hd : PolynomiallyBounded d)
    (hQsdh : QSDHHard P setup) :
    Game.Indistinguishable (kzgEvalBindingGame P setup d) (fun _ _ => PMF.pure false)
      KzgBindAdversary.IsPPT := by
  intro adversary hA
  exact negligible_of_le
    (hQsdh d hd (kzgBindToQsdhAdversary adversary) (isPPT_kzgBindToQsdhAdversary hA))
    fun n => by
      simpa only [Game.advantage_pure_false] using
        succProbability_kzgEvalBindingGame_le P setup d adversary n

end Reduction

section NonVacuity

/-- Constant-output poly-time attacker breaking single-point KZG evaluation binding whenever
`τ = 0` (`comm = 0`, `z = 1`, `(0, 0)` and `(1, g₀)`). -/
@[expose] def kzgZeroTauAttacker (P : PairingGroupFamily) : KzgBindAdversary P :=
  fun _ inp => pure ⟨0, 1, 0, 0, 1, P.G₀.generator inp.desc⟩

private theorem computableInPolyTime_kzgZeroTauAttacker (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun x : ℕ × QSDHInput P =>
        toKzgBindWord x.2.desc ⟨0, 1, 0, 0, 1, P.G₀.generator x.2.desc⟩)
      (encProd encUnary (encQSDHInput P)) encKzgBindWord := by
  have hd : ComputableInPolyTime (fun x : ℕ × QSDHInput P => x.2.desc)
      (encProd encUnary (encQSDHInput P)) P.G₀.encDesc := by fun_prop
  have h0 : ComputableInPolyTime (fun x : ℕ × QSDHInput P => P.G₀.encode x.2.desc 0)
      (encProd encUnary (encQSDHInput P)) encBits := by
    have hs : ComputableInPolyTime (fun x : ℕ × QSDHInput P =>
        P.G₀.smul (x.2.desc, 0, P.G₀.encode x.2.desc (P.G₀.generator x.2.desc)))
        (encProd encUnary (encQSDHInput P)) encBits := by polytime
    exact hs.of_enc_eq fun x => by
      simp only [P.G₀.smul_encode, Nat.cast_zero, zero_smul]
  have h1 : ComputableInPolyTime (fun _ : ℕ × QSDHInput P => (1 : ℕ))
      (encProd encUnary (encQSDHInput P)) encNat := ComputableInPolyTime.const 1
  have hz : ComputableInPolyTime (fun _ : ℕ × QSDHInput P => (0 : ℕ))
      (encProd encUnary (encQSDHInput P)) encNat := ComputableInPolyTime.const 0
  have hp : ComputableInPolyTime
      (fun x : ℕ × QSDHInput P => P.G₀.encode x.2.desc (P.G₀.generator x.2.desc))
      (encProd encUnary (encQSDHInput P)) encBits := by fun_prop
  have h1val : ComputableInPolyTime
      (fun x : ℕ × QSDHInput P => (1 : ZMod (P.G₀.order x.2.desc)).val)
      (encProd encUnary (encQSDHInput P)) encNat := by
    refine h1.of_enc_eq fun x => ?_
    have : Fact (1 < P.G₀.order x.2.desc) := ⟨(P.G₀.prime_order _).one_lt⟩
    exact congrArg encNat (ZMod.val_one (P.G₀.order x.2.desc))
  refine (encKzgBindWord_mk_polyTime h0 h1val hz h0 h1val hp).of_enc_eq fun x => ?_
  have : NeZero (P.G₀.order x.2.desc) := ⟨(P.G₀.prime_order _).ne_zero⟩
  simp only [toKzgBindWord, ZMod.val_zero]

/-- `kzgZeroTauAttacker` runs in uniform strict polynomial time. -/
theorem isPPT_kzgZeroTauAttacker (P : PairingGroupFamily) :
    (kzgZeroTauAttacker P).IsPPT := by
  refine (computableInPolyTime_kzgZeroTauAttacker P).isPPTOn.congr fun x => ?_
  dsimp only [kzgZeroTauAttacker]
  simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]

private theorem isEvalEquivocation_zeroTau (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ) :
    isEvalEquivocation P desc d 0 ⟨0, 1, 0, 0, 1, P.G₀.generator desc⟩ = true := by
  have : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  have : Nontrivial (ZMod (P.G₀.order desc)) :=
    ZMod.nontrivial_iff.mpr (P.G₀.prime_order desc).ne_one
  simp only [isEvalEquivocation, Bool.and_eq_true, decide_eq_true_eq,
    kzgVerifySingle_eq_true_iff, KZGSRS.setup,
    zero_smul, zero_sub, sub_zero, map_zero, LinearMap.zero_apply, one_smul,
    map_neg, LinearMap.neg_apply, neg_zero]
  exact ⟨⟨zero_ne_one, trivial⟩, trivial⟩

/-- **Non-vacuity concrete lower bound:** on any fixed group parameter `desc`, `kzgZeroTauAttacker`
wins `kzgEvalBindingGame` with probability at least `1 / P.G₀.order desc`. -/
theorem succProbability_kzgZeroTauAttacker_ge (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (d : ℕ → ℕ) (n : ℕ) :
    (1 : ℝ≥0) / (P.G₀.order desc : ℝ≥0) ≤
      Game.succProbability (kzgEvalBindingGame P (fun _ => PMF.pure desc) d
        (kzgZeroTauAttacker P) n) := by
  have hge : ((P.G₀.order desc : ℝ≥0∞)⁻¹) ≤
      (kzgEvalBindingGame P (fun _ => PMF.pure desc) d (kzgZeroTauAttacker P) n) true := by
    simp only [kzgEvalBindingGame, kzgZeroTauAttacker, Bind.bind, PMF.bind_apply,
      ProbComp.eval_pure, show (pure : Bool → PMF Bool) = PMF.pure from rfl, PMF.pure_apply,
      PMF.uniformOfFintype_apply, ZMod.card, ite_mul, one_mul, zero_mul, tsum_ite_eq]
    refine le_trans ?_ (le_tsum _ (0 : ZMod (P.G₀.order desc)))
    convert le_rfl
    simp only [isEvalEquivocation_zeroTau, ↓reduceIte, mul_one]
  rw [Game.succProbability, one_div]
  ennreal_to_nnreal at hge
  exact hge

/-- **Asymptotic non-vacuity refutation:** KZG evaluation binding fails for every fixed group
parameter `desc`. -/
theorem not_kzgEvalBinding_const_group (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ → ℕ) :
    ¬ Game.Indistinguishable (kzgEvalBindingGame P (fun _ => PMF.pure desc) d)
        (fun _ _ => PMF.pure false) KzgBindAdversary.IsPPT := by
  intro h
  have hneg := h (kzgZeroTauAttacker P) (isPPT_kzgZeroTauAttacker P)
  have hpos : (1 : ℝ≥0) / (P.G₀.order desc : ℝ≥0) ≠ 0 := by
    simp [(P.G₀.prime_order desc).ne_zero]
  exact not_negligible_const hpos (negligible_of_le hneg fun n => by
    simpa only [Game.advantage_pure_false] using
      succProbability_kzgZeroTauAttacker_ge P desc d n)

end NonVacuity

end Cslib.Crypto.Protocols.KZG
