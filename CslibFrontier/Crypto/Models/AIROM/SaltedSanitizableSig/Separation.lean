/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Games
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Immutability
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.SanitizerAccountability
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.SignerAccountability
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Transparency
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith

/-!
# Unsalted Preprocessing Attacks and Salted-vs.-Unsalted Separations

Demonstrates that per-key public salting is strictly necessary for all four `AI-ROM` security
properties of salted random-oracle sanitizable signatures:

1. **Immutability and Sanitizer-Accountability (`unsaltedImmutForgeAdversary`)**: without salt
   (`Salt = Unit`), whenever `|SigPK -> R| <= 2 ^ S`, a zero-online-query preprocessing adversary
   precomputes a valid fresh forgery on a fixed message `m0` and breaks both Immutability and
   Sanitizer-Accountability with exact probability `1`. With `Salt = BitString 16` (identical
   parameters otherwise), every `(8, 0)`-`AI-ROM` adversary has success probability `< 1 / 8`.
2. **Signer-Accountability (`unsaltedSigAccFrameAdversary`)**: without salt (`Salt = Unit`),
   whenever `|SanPK -> R^5| <= 2 ^ S`, a zero-online-query preprocessing adversary precomputes a
   chameleon collision framing the sanitizer and breaks Signer-Accountability with exact
   probability `1`. With `Salt = BitString 16` (identical parameters otherwise, `q = 0, T = 0`),
   every `(40, 0)`-`AI-ROM` adversary has framing probability `< 1 / 8`.
3. **Transparency (`unsaltedTranspAdversary`)**: without salt (`Salt = Unit`), storing a
   1-bit-per-commitment lookup table in `S = 16` bits (`R = Fin 4 -> ZMod 2`, `Nonce = BitString 4`)
   breaks Transparency at `q = 1, T = 0` with advantage `>= 1 / 10`. With `Salt = BitString 16`,
   every `(16, 0)`-`AI-ROM` adversary has distinguishing advantage `< 1 / 12`.

## Main results

* `Cslib.Crypto.AIROM.SaltedSanitizableSig.succProbability_unsaltedImmutForgeAdversary_eq_one`
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.succProbability_unsaltedSanAccForgeAdversary_eq_one`
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.succProbability_unsaltedSigAccFrameAdversary_eq_one`
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.advantage_unsaltedTranspAdversary_ge`
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.salted_vs_unsalted_immut_separation`
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.salted_vs_unsalted_sanAcc_separation`
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.salted_vs_unsalted_sigAcc_separation`
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.salted_vs_unsalted_transp_separation`
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Unsalted Immutability & Sanitizer-Accountability Forgery Attack -/

section UnsaltedImmutSanAcc

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) Immutability and
Sanitizer-Accountability: stores `pkSig |-> (fSig pkSig).symm (H ((), .sig pkSan0 m0.fixed 0
(H ((), .cham {fixed := m0.fixed, tagCom := 0, mutable := m0.mutable, tag := 0}) +
fSan pkSan0 0)))` whenever `|SigPK -> R| <= 2 ^ S`. -/
public noncomputable def unsaltedImmutForgeAdversary
    {SigPK SanPK FixMsg MutMsg Nonce R State : Type}
    [AddCommGroup R] [Fintype SigPK] [DecidableEq SigPK] [Fintype R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (pkSan0 : SanPK) (m0 : SanitMsg FixMsg MutMsg) {S : ℕ}
    (hS : Fintype.card (SigPK → R) ≤ 2 ^ S) :
    MalSanAdversary SigPK SanPK Unit FixMsg MutMsg Nonce R State S where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe _ hS fun pkSig =>
      (fSig pkSig).symm (H ((), .sig pkSan0 m0.fixed 0
        (H ((), .cham ⟨m0.fixed, 0, m0.mutable, 0⟩) + fSan pkSan0 0)))
  online σ c :=
    pure (.forge pkSan0 m0
      ⟨(), 0, 0, 0, Function.invFun (BitString.fintypeEncodingOfCardLe _ hS) σ c.pkSig⟩)

/-- `unsaltedImmutForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedImmutForgeAdversary
    {SigPK SanPK FixMsg MutMsg Nonce R State : Type}
    [AddCommGroup R] [Fintype SigPK] [DecidableEq SigPK] [Fintype R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (pkSan0 : SanPK) (m0 : SanitMsg FixMsg MutMsg) {S : ℕ}
    (hS : Fintype.card (SigPK → R) ≤ 2 ^ S) :
    (unsaltedImmutForgeAdversary (Nonce := Nonce) (State := State) fSig fSan pkSan0 m0
      hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted Immutability Break.** Without salt (`Salt = Unit`), whenever `|SigPK -> R| <= 2 ^ S`,
`unsaltedImmutForgeAdversary` breaks Immutability with exact probability `1` using zero online
random-oracle queries. -/
public theorem succProbability_unsaltedImmutForgeAdversary_eq_one
    {SigPK SanPK FixMsg MutMsg Nonce R State : Type}
    [AddCommGroup R] [Fintype SigPK] [Nonempty SigPK] [DecidableEq SigPK]
    [Fintype SanPK] [DecidableEq SanPK] [Fintype FixMsg] [DecidableEq FixMsg]
    [Fintype MutMsg] [DecidableEq MutMsg] [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce]
    [Fintype R] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (q : ℕ)
    (pkSan0 : SanPK) (m0 : SanitMsg FixMsg MutMsg) {S : ℕ}
    (hS : Fintype.card (SigPK → R) ≤ 2 ^ S) :
    Game.succProbability (immutGame (Salt := Unit) fSig fSan q
      (unsaltedImmutForgeAdversary (Nonce := Nonce) (State := State) fSig fSan pkSan0 m0 hS)) =
      1 := by
  have hgame : immutGame (Salt := Unit) fSig fSan q
      (unsaltedImmutForgeAdversary (Nonce := Nonce) (State := State) fSig fSan pkSan0 m0 hS) =
      PMF.pure true := by
    unfold immutGame airomGame immutExp unsaltedImmutForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun pk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    rw [immutLoop]
    simp only [run_bind, run_pure, pure_bind, saltedSanitVerifyOracle, run_query, sigChamInput,
      ProbComp.eval_pure]
    rw [Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe (SigPK → R) hS).injective]
    simp
  rw [hgame]
  simp [Game.succProbability]

/-- **Unsalted Sanitizer-Accountability Break.** The same zero-query adversary breaks
Sanitizer-Accountability with exact probability `1` when `Salt = Unit`. -/
public theorem succProbability_unsaltedSanAccForgeAdversary_eq_one
    {SigPK SanPK FixMsg MutMsg Nonce R State : Type}
    [AddCommGroup R] [Fintype SigPK] [Nonempty SigPK] [DecidableEq SigPK]
    [Fintype SanPK] [DecidableEq SanPK] [Fintype FixMsg] [DecidableEq FixMsg]
    [Fintype MutMsg] [DecidableEq MutMsg] [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce]
    [Fintype R] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (q : ℕ)
    (pkSan0 : SanPK) (m0 : SanitMsg FixMsg MutMsg) {S : ℕ}
    (hS : Fintype.card (SigPK → R) ≤ 2 ^ S) :
    Game.succProbability (sanAccGame (Salt := Unit) fSig fSan q
      (unsaltedImmutForgeAdversary (Nonce := Nonce) (State := State) fSig fSan pkSan0 m0 hS)) =
      1 := by
  have hgame : sanAccGame (Salt := Unit) fSig fSan q
      (unsaltedImmutForgeAdversary (Nonce := Nonce) (State := State) fSig fSan pkSan0 m0 hS) =
      PMF.pure true := by
    unfold sanAccGame airomGame sanAccExp unsaltedImmutForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun pk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    rw [sanAccLoop]
    simp only [run_bind, run_pure, pure_bind, saltedSanitVerifyOracle, saltedSanitProof,
      saltedSanitJudgeGivenVerOracle, run_query, sigChamInput]
    rw [Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe (SigPK → R) hS).injective]
    simp
  rw [hgame]
  simp [Game.succProbability]

end UnsaltedImmutSanAcc

/-! ### Unsalted Signer-Accountability Framing Attack -/

section UnsaltedSigAcc

private noncomputable def frameTuple {SigPK SanPK FixMsg MutMsg Nonce R : Type} [AddCommGroup R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (pkSig0 : SigPK) (mFix0 : FixMsg) (mMut0 mMut1 : MutMsg) (x0 : Nonce) (d : R)
    (H : Unit × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (pkSan : SanPK) :
    R × R × R × R × R :=
  let tc := H ((), .com x0)
  let t0 := H ((), .tag x0 mFix0 mMut0)
  let t1 := H ((), .tag x0 mFix0 mMut1) + d
  let c0 := H ((), .cham ⟨mFix0, tc, mMut0, t0⟩)
  let c1 := H ((), .cham ⟨mFix0, tc, mMut1, t1⟩)
  let r1 := (fSan pkSan).symm (c0 - c1)
  let s := (fSig pkSig0).symm (H ((), .sig pkSan mFix0 tc c0))
  (tc, t0, t1, r1, s)

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) Signer-Accountability:
precomputes a valid chameleon collision framing the sanitizer for every `pkSan` whenever
`|SanPK -> R^5| <= 2 ^ S`. -/
public noncomputable def unsaltedSigAccFrameAdversary
    {SigPK SanPK FixMsg MutMsg Nonce R State : Type}
    [AddCommGroup R] [Fintype SanPK] [DecidableEq SanPK] [Fintype R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (pkSig0 : SigPK) (mFix0 : FixMsg) (mMut0 mMut1 : MutMsg) (x0 : Nonce) (d : R) {S : ℕ}
    (hS : Fintype.card (SanPK → R × R × R × R × R) ≤ 2 ^ S) :
    MalSigAdversary SigPK SanPK Unit FixMsg MutMsg Nonce R State S where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe _ hS (frameTuple fSig fSan pkSig0 mFix0 mMut0 mMut1 x0 d H)
  online σ c :=
    let (tc, t0, t1, r1, s) := Function.invFun (BitString.fintypeEncodingOfCardLe _ hS) σ c.pkSan
    pure (.frame pkSig0 ⟨mFix0, mMut1⟩ ⟨(), tc, t1, r1, s⟩ (some ⟨x0, mMut0, t0, 0⟩))

/-- `unsaltedSigAccFrameAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedSigAccFrameAdversary
    {SigPK SanPK FixMsg MutMsg Nonce R State : Type}
    [AddCommGroup R] [Fintype SanPK] [DecidableEq SanPK] [Fintype R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (pkSig0 : SigPK) (mFix0 : FixMsg) (mMut0 mMut1 : MutMsg) (x0 : Nonce) (d : R) {S : ℕ}
    (hS : Fintype.card (SanPK → R × R × R × R × R) ≤ 2 ^ S) :
    (unsaltedSigAccFrameAdversary (State := State) fSig fSan pkSig0 mFix0 mMut0 mMut1 x0 d
      hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted Signer-Accountability Break.** Without salt (`Salt = Unit`), for any `mMut0 != mMut1`
and `d != 0`, whenever `|SanPK -> R^5| <= 2 ^ S`, `unsaltedSigAccFrameAdversary` frames the honest
sanitizer with exact probability `1` using zero online random-oracle queries. -/
public theorem succProbability_unsaltedSigAccFrameAdversary_eq_one
    {SigPK SanPK FixMsg MutMsg Nonce R State : Type}
    [AddCommGroup R] [Fintype SanPK] [Nonempty SanPK] [DecidableEq SanPK]
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    [Fintype Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (q : ℕ)
    (pkSig0 : SigPK) (mFix0 : FixMsg) {mMut0 mMut1 : MutMsg} (hm : mMut0 ≠ mMut1)
    (x0 : Nonce) {d : R} (hd : d ≠ 0) {S : ℕ}
    (hS : Fintype.card (SanPK → R × R × R × R × R) ≤ 2 ^ S) :
    Game.succProbability (sigAccGame (Salt := Unit) fSig fSan q
      (unsaltedSigAccFrameAdversary (State := State) fSig fSan pkSig0 mFix0 mMut0 mMut1 x0 d
        hS)) = 1 := by
  have hgame : sigAccGame (Salt := Unit) fSig fSan q
      (unsaltedSigAccFrameAdversary (State := State) fSig fSan pkSig0 mFix0 mMut0 mMut1 x0 d
        hS) = PMF.pure true := by
    unfold sigAccGame airomGame sigAccExp unsaltedSigAccFrameAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun pk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    rw [sigAccLoop]
    simp only [run_bind, run_pure, pure_bind, saltedSanitVerifyOracle,
      saltedSanitJudgeGivenVerOracle, run_query, sigChamInput]
    rw [Function.leftInverse_invFun
      (BitString.fintypeEncodingOfCardLe (SanPK → R × R × R × R × R) hS).injective]
    have hne : H ((), .tag x0 mFix0 mMut1) ≠ H ((), .tag x0 mFix0 mMut1) + d := fun h =>
      hd (add_left_cancel (a := H ((), .tag x0 mFix0 mMut1)) (by simpa using h))
    simp [frameTuple, hm, hne]
  rw [hgame]
  simp [Game.succProbability]

end UnsaltedSigAcc

/-! ### Unsalted Transparency Distinguishing Attack -/

section UnsaltedTransp

private def zmod4Bit (v : Fin 4 → ZMod 2) : Bool := decide (v 0 = 0)

private noncomputable def unsaltedTagTable
    (H : Unit × SanitRoQuery Unit Unit Unit (BitString 4) (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2)) :
    (Fin 4 → ZMod 2) → Bool :=
  Function.extend (fun x : BitString 4 => H ((), .com x))
    (fun x => zmod4Bit (H ((), .tag x () ()))) (fun _ => false)

private theorem card_zmod4_table : Fintype.card ((Fin 4 → ZMod 2) → Bool) ≤ 2 ^ 16 := by
  simp [ZMod.card]

/-- Zero-RO-query `16`-bit preprocessing distinguisher against unsalted (`Salt = Unit`) Transparency
on `R = Fin 4 -> ZMod 2`, `Nonce = BitString 4`, `q = 1`. Stores `unsaltedTagTable H` mapping each
commitment value `tc` in the image of `H ((), .com ...)` to the first bit of `H ((), .tag x () ())`
for a canonical preimage `x`. -/
public noncomputable def unsaltedTranspAdversary :
    TranspAdversary Unit Unit Unit Unit Unit (BitString 4) (Fin 4 → ZMod 2) Unit 16 where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe ((Fin 4 → ZMod 2) → Bool) card_zmod4_table
      (unsaltedTagTable H)
  online σ c :=
    match c.reply with
    | none => pure (.lor () () () ())
    | some (_, some sig) =>
      let tbl := Function.invFun
        (BitString.fintypeEncodingOfCardLe ((Fin 4 → ZMod 2) → Bool) card_zmod4_table) σ
      pure (.guess (tbl sig.tagCom == zmod4Bit sig.tag))
    | some (_, none) => pure (.guess false)

/-- `unsaltedTranspAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedTranspAdversary :
    unsaltedTranspAdversary.IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    unfold unsaltedTranspAdversary
    dsimp only
    cases c.reply with
    | none => exact .pure _ 0
    | some p =>
      rcases p with ⟨_, o⟩
      cases o <;> exact .pure _ 0

private theorem sum_zmod4Bit_beq (b : Bool) :
    ∑ y : Fin 4 → ZMod 2, (PMF.uniformOfFintype (Fin 4 → ZMod 2) y).toReal *
      (if (b == zmod4Bit y) then (1 : ℝ) else 0) = 1 / 2 := by
  have hcnt : (∑ y : Fin 4 → ZMod 2, if (b == zmod4Bit y) then (1 : ℕ) else 0) = 8 := by
    cases b <;> decide
  simp only [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  have hR : (Fintype.card (Fin 4 → ZMod 2) : ℝ) = 16 := by simp [ZMod.card]
  have hcntR : (∑ y : Fin 4 → ZMod 2, if (b == zmod4Bit y) then (1 : ℝ) else 0) = 8 := by
    exact_mod_cast hcnt
  rw [hR, hcntR]
  norm_num

private theorem prob_unsaltedTransp_guess_step
    (fSig : Unit → (Fin 4 → ZMod 2) ≃ (Fin 4 → ZMod 2))
    (fSan : Unit → (Fin 4 → ZMod 2) ≃+ (Fin 4 → ZMod 2))
    (H : Unit × SanitRoQuery Unit Unit Unit (BitString 4) (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2))
    (b : Bool) (tc t r pre : Fin 4 → ZMod 2) :
    Pr[(transpLoop fSig fSan () () () b
        (unsaltedTranspAdversary.online (unsaltedTranspAdversary.preprocess H)) 0
        (some ((), some ⟨(), tc, t, r, pre⟩))).run fun q => pure (H q)] =
      if (unsaltedTagTable H tc == zmod4Bit t) then (1 : ℝ) else 0 := by
  rw [transpLoop]
  simp only [unsaltedTranspAdversary, run_pure, pure_bind, ProbComp.eval_pure]
  rw [Function.leftInverse_invFun
    (BitString.fintypeEncodingOfCardLe _ card_zmod4_table).injective]
  cases (unsaltedTagTable H tc == zmod4Bit t) <;> simp

private theorem prob_unsaltedTransp_true
    (fSig : Unit → (Fin 4 → ZMod 2) ≃ (Fin 4 → ZMod 2))
    (fSan : Unit → (Fin 4 → ZMod 2) ≃+ (Fin 4 → ZMod 2)) :
    (Game.succProbability (transpGame (Salt := Unit) fSig fSan 1 true
      unsaltedTranspAdversary) : ℝ) = 1 / 2 := by
  rw [Game.coe_succProbability, transpGame, airomGame, Probability.PMF.bind_apply_toReal]
  have hH (H : Unit × SanitRoQuery Unit Unit Unit (BitString 4) (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2)) :
      Pr[(transpExp fSig fSan 1 true (unsaltedTranspAdversary.online
          (unsaltedTranspAdversary.preprocess H))).run fun q => pure (H q)] = 1 / 2 := by
    unfold transpExp
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal,
      Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Fintype.sum_unique]
    rw [transpLoop]
    have hinit : unsaltedTranspAdversary.online (unsaltedTranspAdversary.preprocess H)
        ⟨(), (), (), none⟩ = pure (.lor () () () ()) := rfl
    rw [hinit]
    simp only [run_bind, pure_bind, ProbComp.eval_bind]
    have hlor : ProbComp.eval ((transpLorOracle fSig fSan () () () true () () ()).run
        fun q => pure (H q)) =
        (PMF.uniformOfFintype (BitString 4)).bind fun x =>
          ProbComp.eval (saltedSanitFreshTag fSig fSan H () () () () () x) := by
      simp only [transpLorOracle, saltedSanitSignOracle, ↓reduceIte, run_bind, run_sample,
        run_query, run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun x => ?_)
      simpa only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        saltedSanitSignDet, saltedSanitSanitDet, sigChamInput, saltedRoChameleonHash,
        show ∀ c0 c1 r0 : Fin 4 → ZMod 2, c0 + fSan () r0 - c1 = c0 - c1 + fSan () r0 from
          fun _ _ _ => by abel] using
          eval_sanit_sign_eq_signFreshTag fSig fSan H () () () () () () x
    rw [hlor, PMF.bind_bind]
    simp only [saltedSanitFreshTag, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, Probability.PMF.bind_apply_toReal, PMF.pure_bind]
    simp_rw [prob_unsaltedTransp_guess_step fSig fSan H true, ← Finset.sum_mul,
      Probability.PMF.sum_toReal, one_mul, sum_zmod4Bit_beq, ← Finset.sum_mul,
      Probability.PMF.sum_toReal, one_mul]
  simp_rw [hH, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

private theorem prob_unsaltedTransp_false_ge
    (fSig : Unit → (Fin 4 → ZMod 2) ≃ (Fin 4 → ZMod 2))
    (fSan : Unit → (Fin 4 → ZMod 2) ≃+ (Fin 4 → ZMod 2)) :
    (3 / 5 : ℝ) ≤
      (Game.succProbability (transpGame (Salt := Unit) fSig fSan 1 false
        unsaltedTranspAdversary) : ℝ) := by
  let D := Unit × SanitRoQuery Unit Unit Unit (BitString 4) (Fin 4 → ZMod 2)
  let R4 := Fin 4 → ZMod 2
  have hH (H : D → R4) :
      ((Finset.univ.image fun x : BitString 4 => H ((), .com x)).card : ℝ) / 16 ≤
        Pr[(transpExp fSig fSan 1 false (unsaltedTranspAdversary.online
            (unsaltedTranspAdversary.preprocess H))).run fun q => pure (H q)] := by
    have heq : Pr[(transpExp fSig fSan 1 false (unsaltedTranspAdversary.online
          (unsaltedTranspAdversary.preprocess H))).run fun q => pure (H q)] =
        (16 : ℝ)⁻¹ * ∑ x : BitString 4,
          if zmod4Bit (H ((), .tag x () ())) = unsaltedTagTable H (H ((), .com x))
          then (1 : ℝ) else 0 := by
      unfold transpExp
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
        Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal,
        Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Fintype.sum_unique]
      rw [transpLoop]
      have hinit : unsaltedTranspAdversary.online (unsaltedTranspAdversary.preprocess H)
          ⟨(), (), (), none⟩ = pure (.lor () () () ()) := rfl
      rw [hinit]
      simp only [transpLorOracle, saltedSanitSignOracle, Bool.false_eq_true, ↓reduceIte,
        run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
        Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal,
        BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← Finset.mul_sum, show ((2 ^ 4 : ℕ) : ℝ) = 16 by norm_num]
      refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      simp_rw [prob_unsaltedTransp_guess_step fSig fSan H false, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
        ZMod.card]
      rw [show ((2 ^ 4 : ℕ) : ℝ) * (((2 ^ 4 : ℕ) : ℝ))⁻¹ = 1 by norm_num, one_mul]
      cases unsaltedTagTable H (H ((), .com x)) <;> cases zmod4Bit (H ((), .tag x () ())) <;> simp
    rw [heq, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (image_card_le_sum_extend
      (fun x : BitString 4 => H ((), .com x)) (fun x _ => zmod4Bit (H ((), .tag x () ())))
      (fun _ => false)) (by positivity)
  rw [Game.coe_succProbability, transpGame, airomGame, Probability.PMF.bind_apply_toReal]
  let eCom : BitString 4 ↪ D :=
    ⟨fun x => ((), .com x), fun _ _ h => by
      injection h with _ h'
      injection h'⟩
  have hexp := expected_image_card_uniformOracle (R := R4) eCom
  have hR16 : Fintype.card R4 = 16 := by simp [R4, ZMod.card]
  have hK16 : Fintype.card (BitString 4) = 16 := by simp [BitString]
  have hpow := one_sub_inv_pow_le_two_fifths (n := 16) (by omega)
  rw [hR16, hK16] at hexp
  have hsum : (3 / 5 : ℝ) ≤ ∑ H : D → R4, (uniformOracle D R4 H).toReal *
      (((Finset.univ.image fun x : BitString 4 => H (eCom x)).card : ℝ) / 16) := by
    simp_rw [div_eq_inv_mul, ← mul_assoc, mul_comm _ (16 : ℝ)⁻¹, mul_assoc, ← Finset.mul_sum, hexp]
    push_cast at hpow ⊢
    linarith
  exact hsum.trans (Finset.sum_le_sum fun H _ =>
    mul_le_mul_of_nonneg_left (hH H) ENNReal.toReal_nonneg)

/-- **Unsalted Transparency Break.** Without salt (`Salt = Unit`), `unsaltedTranspAdversary`
achieves distinguishing advantage at least `1 / 10` using `S = 16` bits of advice, `q = 1`
challenge query, and `T = 0` online random-oracle queries. -/
public theorem advantage_unsaltedTranspAdversary_ge
    (fSig : Unit → (Fin 4 → ZMod 2) ≃ (Fin 4 → ZMod 2))
    (fSan : Unit → (Fin 4 → ZMod 2) ≃+ (Fin 4 → ZMod 2)) :
    (1 / 10 : ℝ) ≤ (Game.advantage (transpGame (Salt := Unit) fSig fSan 1 false
      unsaltedTranspAdversary) (transpGame (Salt := Unit) fSig fSan 1 true
      unsaltedTranspAdversary) : ℝ) := by
  rw [Game.coe_advantage, prob_unsaltedTransp_true]
  have hge := prob_unsaltedTransp_false_ge fSig fSan
  exact le_trans (by linarith) (le_abs_self _)

end UnsaltedTransp

/-! ### Concrete Salted-vs.-Unsalted Separation Theorems -/

section Separations

/-- **Salted vs. Unsalted Immutability Separation.** Identical parameters except `Salt = Unit` vs.
`Salt = BitString 16` (`R = Fin 8 -> ZMod 2`, `Nonce = BitString 8`, `S = 8`, `q = 1`, `T = 0`):
unsalted Immutability is broken with probability `1`, whereas every `(8, 0)`-`AI-ROM` adversary
against the salted scheme has forgery probability `< 1 / 8`. -/
public theorem salted_vs_unsalted_immut_separation
    (fSig : Unit → (Fin 8 → ZMod 2) ≃ (Fin 8 → ZMod 2))
    (fSan : Unit → (Fin 8 → ZMod 2) ≃+ (Fin 8 → ZMod 2)) :
    (∃ (hS : Fintype.card (Unit → Fin 8 → ZMod 2) ≤ 2 ^ 8),
      (unsaltedImmutForgeAdversary (Nonce := BitString 8) (State := Unit) fSig fSan ()
        ⟨(), ()⟩ hS).IsQueryBounded 0 ∧
      Game.succProbability (immutGame (Salt := Unit) fSig fSan 1
        (unsaltedImmutForgeAdversary (Nonce := BitString 8) (State := Unit) fSig fSan ()
          ⟨(), ()⟩ hS)) = 1) ∧
    (∀ {State : Type}
      (A : MalSanAdversary Unit Unit (BitString 16) Unit Unit (BitString 8)
        (Fin 8 → ZMod 2) State 8),
      A.IsQueryBounded 0 →
      (Game.succProbability (immutGame fSig fSan 1 A) : ℝ) < 1 / 8) := by
  constructor
  · have hS : Fintype.card (Unit → Fin 8 → ZMod 2) ≤ 2 ^ 8 := by simp [ZMod.card]
    exact ⟨hS, isQueryBounded_unsaltedImmutForgeAdversary fSig fSan () ⟨(), ()⟩ hS,
      succProbability_unsaltedImmutForgeAdversary_eq_one fSig fSan 1 () ⟨(), ()⟩ hS⟩
  · intro State A hA
    have h := airom_immut_le_two_of_targetInvert_le (q := 1) (T := 0) (P := 120) (slack := 4)
      (eps_inv := 0) fSig fSan A hA (by norm_num) (by norm_num) fun O σ => by
        simp [Game.succProbability]
    have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
    have hR : Fintype.card (Fin 8 → ZMod 2) = 2 ^ 8 := by simp [ZMod.card]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hR, h2pow] at h
    linarith

/-- **Salted vs. Unsalted Sanitizer-Accountability Separation.** Identical parameters except
`Salt = Unit` vs. `Salt = BitString 16` (`R = Fin 8 -> ZMod 2`, `Nonce = BitString 8`, `S = 8`,
`q = 1`, `T = 0`): unsalted Sanitizer-Accountability is broken with probability `1`, whereas every
`(8, 0)`-`AI-ROM` adversary against the salted scheme succeeds with probability `< 1 / 8`. -/
public theorem salted_vs_unsalted_sanAcc_separation
    (fSig : Unit → (Fin 8 → ZMod 2) ≃ (Fin 8 → ZMod 2))
    (fSan : Unit → (Fin 8 → ZMod 2) ≃+ (Fin 8 → ZMod 2)) :
    (∃ (hS : Fintype.card (Unit → Fin 8 → ZMod 2) ≤ 2 ^ 8),
      (unsaltedImmutForgeAdversary (Nonce := BitString 8) (State := Unit) fSig fSan ()
        ⟨(), ()⟩ hS).IsQueryBounded 0 ∧
      Game.succProbability (sanAccGame (Salt := Unit) fSig fSan 1
        (unsaltedImmutForgeAdversary (Nonce := BitString 8) (State := Unit) fSig fSan ()
          ⟨(), ()⟩ hS)) = 1) ∧
    (∀ {State : Type}
      (A : MalSanAdversary Unit Unit (BitString 16) Unit Unit (BitString 8)
        (Fin 8 → ZMod 2) State 8),
      A.IsQueryBounded 0 →
      (Game.succProbability (sanAccGame fSig fSan 1 A) : ℝ) < 1 / 8) := by
  constructor
  · have hS : Fintype.card (Unit → Fin 8 → ZMod 2) ≤ 2 ^ 8 := by simp [ZMod.card]
    exact ⟨hS, isQueryBounded_unsaltedImmutForgeAdversary fSig fSan () ⟨(), ()⟩ hS,
      succProbability_unsaltedSanAccForgeAdversary_eq_one fSig fSan 1 () ⟨(), ()⟩ hS⟩
  · intro State A hA
    have h := airom_sanAcc_le_two_of_targetInvert_le (q := 1) (T := 0) (P := 120) (slack := 4)
      (eps_inv := 0) fSig fSan A hA (by norm_num) (by norm_num) fun O σ => by
        simp [Game.succProbability]
    have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
    have hN : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
    have hR : Fintype.card (Fin 8 → ZMod 2) = 2 ^ 8 := by simp [ZMod.card]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hN, hR, h2pow] at h
    linarith

/-- **Salted vs. Unsalted Signer-Accountability Separation.** Identical parameters except
`Salt = Unit` vs. `Salt = BitString 16` (`R = Fin 8 -> ZMod 2`, `MutMsg = Bool`, `S = 40`,
`q = 0`, `T = 0`): unsalted Signer-Accountability is broken with probability `1`, whereas every
`(40, 0)`-`AI-ROM` adversary against the salted scheme succeeds with probability `< 1 / 8`. -/
public theorem salted_vs_unsalted_sigAcc_separation
    (fSig : Unit → (Fin 8 → ZMod 2) ≃ (Fin 8 → ZMod 2))
    (fSan : Unit → (Fin 8 → ZMod 2) ≃+ (Fin 8 → ZMod 2)) :
    (∃ (hS : Fintype.card (Unit → (Fin 8 → ZMod 2) × (Fin 8 → ZMod 2) × (Fin 8 → ZMod 2) ×
        (Fin 8 → ZMod 2) × (Fin 8 → ZMod 2)) ≤ 2 ^ 40),
      (unsaltedSigAccFrameAdversary (State := Unit) fSig fSan () () false true ()
        (fun _ => 1) hS).IsQueryBounded 0 ∧
      Game.succProbability (sigAccGame (Salt := Unit) fSig fSan 0
        (unsaltedSigAccFrameAdversary (State := Unit) fSig fSan () () false true ()
          (fun _ => 1) hS)) = 1) ∧
    (∀ {State : Type}
      (A : MalSigAdversary Unit Unit (BitString 16) Unit Bool Unit (Fin 8 → ZMod 2) State 40),
      A.IsQueryBounded 0 →
      (Game.succProbability (sigAccGame fSig fSan 0 A) : ℝ) < 1 / 8) := by
  constructor
  · have hS : Fintype.card (Unit → (Fin 8 → ZMod 2) × (Fin 8 → ZMod 2) × (Fin 8 → ZMod 2) ×
        (Fin 8 → ZMod 2) × (Fin 8 → ZMod 2)) ≤ 2 ^ 40 := by
      simp [ZMod.card]
    have hd : (fun _ : Fin 8 => (1 : ZMod 2)) ≠ 0 := fun h => by
      have := congrFun h 0
      norm_num at this
    exact ⟨hS, isQueryBounded_unsaltedSigAccFrameAdversary fSig fSan () () false true ()
        (fun _ => 1) hS,
      succProbability_unsaltedSigAccFrameAdversary_eq_one fSig fSan 0 () () Bool.false_ne_true ()
        hd hS⟩
  · intro State A hA
    have h := airom_sigAcc_le_two_of_targetInvert_le (q := 0) (T := 0) (P := 264) (slack := 4)
      (eps_inv := 0) fSig fSan A hA (by norm_num) (by norm_num) fun O σ => by
        simp [Game.succProbability]
    have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
    have hR : Fintype.card (Fin 8 → ZMod 2) = 2 ^ 8 := by simp [ZMod.card]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hR, h2pow] at h
    norm_num at h
    rw [Game.coe_succProbability]
    linarith

/-- **Salted vs. Unsalted Transparency Separation.** Identical parameters except `Salt = Unit` vs.
`Salt = BitString 16` (`R = Fin 4 -> ZMod 2`, `Nonce = BitString 4`, `S = 16`, `q = 1`, `T = 0`):
unsalted Transparency is distinguished with advantage `>= 1 / 10`, whereas every `(16, 0)`-`AI-ROM`
adversary against the salted scheme has distinguishing advantage `< 1 / 12`. -/
public theorem salted_vs_unsalted_transp_separation
    (fSig : Unit → (Fin 4 → ZMod 2) ≃ (Fin 4 → ZMod 2))
    (fSan : Unit → (Fin 4 → ZMod 2) ≃+ (Fin 4 → ZMod 2)) :
    (unsaltedTranspAdversary.IsQueryBounded 0 ∧
      (1 / 10 : ℝ) ≤ (Game.advantage (transpGame (Salt := Unit) fSig fSan 1 false
        unsaltedTranspAdversary) (transpGame (Salt := Unit) fSig fSan 1 true
        unsaltedTranspAdversary) : ℝ)) ∧
    (∀ {State : Type}
      (A : TranspAdversary Unit Unit (BitString 16) Unit Unit (BitString 4)
        (Fin 4 → ZMod 2) State 16),
      A.IsQueryBounded 0 →
      (Game.advantage (transpGame fSig fSan 1 false A) (transpGame fSig fSan 1 true A) : ℝ) <
        1 / 12) := by
  refine ⟨⟨isQueryBounded_unsaltedTranspAdversary, advantage_unsaltedTranspAdversary_ge fSig fSan⟩,
    fun A hA => ?_⟩
  have h := airom_transp_le (S := 16) (q := 1) (T := 0) (P := 12000) (slack := 6) fSig fSan A hA
    (by norm_num) (by norm_num)
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have hN : Fintype.card (BitString 4) = 2 ^ 4 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(6 : ℝ)) = 1 / 64 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  refine h.trans_lt ?_
  rw [hSalt, hN, h2pow]
  norm_num
  linarith

end Separations

end Cslib.Crypto.AIROM.SaltedSanitizableSig
