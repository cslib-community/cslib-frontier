/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.DataStructure.HashFamily.WordRAM.MaskedLimbInsert
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Probability.KWiseIndependent.Restriction
import CslibFrontier.Tactic.Realize

/-!
# Multi-Limb Salted Double-Tabulation Evaluation on the Word RAM

Original multi-limb Word-RAM compilation over
`Cslib.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation` (built over Thorup's double
tabulation [Thorup2013]), supporting #5186.

`evalMultiLimb` evaluates `L` consecutive salts `sStart .. sStart + L - 1` of a bit-packed salted
double-tabulation seed with per-limb bottom-table output width `M_out = b_char`, packs the limbs
with `Cslib.Probability.packLimbs`, and masks the result to `sOut` bits in `Fin (2 ^ sOut)`. Under
`0 < b_char`, `sStart + L ≤ 2 ^ b_char`, `sOut ≤ L * b_char`, `min w₀ R ≤ c_tab * b_char`, and the
joint event `BitPackedDoubleTabulation.GoodTop U w₀ R c_tab d b_char (L * k) W_set α T₁` (Stage-1
injectivity of `multiplyShiftReduced U w₀ R α` on the finite key window `W_set` together with
`(L * k)`-uniqueness of `simpleTabTuple T₁`), `isKWiseIndependentHash_evalMultiLimb_of_goodTop`
proves exact `k`-wise independence on keys restricted to `W_set` over uniformly random bottom
tables `T₂ : DoubleTabBotSeed d b_char b_char` with `(α, T₁)` fixed. On the Word RAM,
`evalMultiLimbGenProg` / `evalMultiLimbProg` execute read-only with empty frame `∅`, exact memory
charge `L * (1 + 2 * d * (c_tab + 2))`, and uniform width-free (`¬ReadsWidth`, zero auxiliary local
work) `Realizes .exact` instruction count `O(L * (1 + d * (c_tab + 2)) + 1)`.

## Main definitions

* `Cslib.DataStructure.HashFamily.WordRAM.MultiLimbDoubleTabulation.evalMultiLimb`: pure `L`-limb
  salted double-tabulation evaluation (`M_out = b_char`) packed with `packLimbs` and masked to
  `Fin (2 ^ sOut)`.
* `Cslib.DataStructure.HashFamily.WordRAM.MultiLimbDoubleTabulation.MultiLimbInput`,
  `encMultiLimbInput`, `MultiLimbPre`: 21-word runtime input record, `word_enc_structure` encoding,
  and safety precondition.
* `Cslib.DataStructure.HashFamily.WordRAM.MultiLimbDoubleTabulation.evalMultiLimbGenProg`,
  `evalMultiLimbProg`: parameter-free and specialized Word-RAM `Memory.Prog` multi-limb evaluators.

## Main results

* `testBit_evalMultiLimb`: bit-level characterization of `evalMultiLimb` for `0 < b_char` and
  `k < sOut`.
* `isKWiseIndependentHash_evalMultiLimb_of_goodTop`: exact `k`-wise independence of `evalMultiLimb`
  (`M_out = b_char`) on keys restricted to `W_set` over uniform `T₂` with `(α, T₁)` fixed under
  `GoodTop ... (L * k) W_set α T₁`, `0 < b_char`, `sStart + L ≤ 2 ^ b_char`, `sOut ≤ L * b_char`,
  and `min w₀ R ≤ c_tab * b_char`.
* `realizes_evalMultiLimbGen`, `clientState_evalMultiLimbGenProg`,
  `clientResult_evalMultiLimbGenProg_lt`: uniform `Realizes .exact` (`¬ReadsWidth`, zero auxiliary
  work) Word-RAM certificate, read-only state preservation, and output range bound `< 2 ^ d.sOut`
  for `evalMultiLimbGenProg`.
* `evalMultiLimbProg_spec`, `memoryCost_evalMultiLimbProg`: read-only `Memory.FramedTriple`
  specification (empty frame `∅`, exact return value equal to `evalMultiLimb`) and exact memory
  charge `L * (1 + 2 * d * (c_tab + 2))`.

## References

* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation,
  and High Independence*][Thorup2013], FOCS 2013, pp. 90–99 (`arXiv:1311.3121`).
-/

public section

namespace Cslib.DataStructure.HashFamily.WordRAM.MultiLimbDoubleTabulation

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open Finset

/-- Assemble `L` consecutive salted evaluations (`sStart .. sStart + L - 1`) of
`BitPackedDoubleTabulation.evalSalted` (with per-limb bottom-table output width `M_out = b_char`)
into `Fin (2 ^ sOut)` via `packLimbs` masked to `sOut` bits. -/
def evalMultiLimb (U w₀ R c_tab d b_char sStart L sOut : ℕ)
    (hs : sStart + L ≤ 2 ^ b_char)
    (θ : BitPackedDoubleTabulation.Seed w₀ c_tab d b_char b_char) (u : Fin U) :
    Fin (2 ^ sOut) :=
  ⟨packLimbs b_char L (fun i =>
      if h : i < L then
        (BitPackedDoubleTabulation.evalSalted U w₀ R c_tab d b_char b_char (2 ^ b_char) θ
          (⟨sStart + i, (Nat.add_lt_add_left h sStart).trans_le hs⟩, u)).val
      else 0) &&& (2 ^ sOut - 1),
    Nat.and_two_pow_sub_one_lt _ sOut⟩

/-- For `0 < b_char` and `k < sOut`, bit `k` of `evalMultiLimb` equals bit `k % b_char` of the
`(sStart + k / b_char)`-th salted evaluation when `k / b_char < L`, and `false` otherwise. -/
theorem testBit_evalMultiLimb {U w₀ R c_tab d b_char sStart L sOut : ℕ}
    {hs : sStart + L ≤ 2 ^ b_char} (hb : 0 < b_char)
    (θ : BitPackedDoubleTabulation.Seed w₀ c_tab d b_char b_char) (u : Fin U)
    {k : ℕ} (hk : k < sOut) :
    (evalMultiLimb U w₀ R c_tab d b_char sStart L sOut hs θ u).val.testBit k =
      if h : k / b_char < L then
        (BitPackedDoubleTabulation.evalSalted U w₀ R c_tab d b_char b_char (2 ^ b_char) θ
          (⟨sStart + k / b_char, (Nat.add_lt_add_left h sStart).trans_le hs⟩, u)).val.testBit
          (k % b_char)
      else false := by
  dsimp only [evalMultiLimb]
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hk, Bool.and_true]
  have hget := testBit_getLimb b_char
    (packLimbs b_char L fun i =>
      if h : i < L then
        (BitPackedDoubleTabulation.evalSalted U w₀ R c_tab d b_char b_char (2 ^ b_char) θ
          (⟨sStart + i, (Nat.add_lt_add_left h sStart).trans_le hs⟩, u)).val
      else 0)
    (k / b_char) (k % b_char)
  rw [decide_eq_true (Nat.mod_lt k hb), Bool.true_and,
    show k / b_char * b_char + k % b_char = k by rw [Nat.mul_comm, Nat.div_add_mod]] at hget
  rw [← hget]
  by_cases h : k / b_char < L
  · rw [dite_eq_left h, getLimb_packLimbs_of_lt b_char h (by simp [h])]
    simp [h]
  · rw [dite_eq_right h, getLimb_packLimbs_of_ge b_char _ (not_lt.mp h), Nat.zero_testBit]

/-- Under `0 < b_char`, `sStart + L ≤ 2 ^ b_char`, `sOut ≤ L * b_char`,
`min w₀ R ≤ c_tab * b_char`, and the joint event `BitPackedDoubleTabulation.GoodTop` at degree
`L * k` on `(α, T₁)` (Stage-1 injectivity of `multiplyShiftReduced U w₀ R α` on `W_set` together
with `(L * k)`-uniqueness of `simpleTabTuple T₁`), `evalMultiLimb` (with `M_out = b_char`) is
exact `k`-wise independent on keys restricted to `W_set` over uniformly random bottom tables
`T₂ : DoubleTabBotSeed d b_char b_char` with `(α, T₁)` fixed. -/
theorem isKWiseIndependentHash_evalMultiLimb_of_goodTop
    {U w₀ R c_tab d b_char sStart L sOut k : ℕ} {W_set : Finset (Fin U)}
    {α : Fin (2 ^ (w₀ - 1))} {T₁ : DoubleTabTopSeed (c_tab + 1) d b_char}
    (hb : 0 < b_char) (hs : sStart + L ≤ 2 ^ b_char) (hcovOut : sOut ≤ L * b_char)
    (hcovIn : min w₀ R ≤ c_tab * b_char)
    (hgood : BitPackedDoubleTabulation.GoodTop U w₀ R c_tab d b_char (L * k) W_set α T₁) :
    IsKWiseIndependentHash k
      (fun (T₂ : DoubleTabBotSeed d b_char b_char) (u : W_set) =>
        evalMultiLimb U w₀ R c_tab d b_char sStart L sOut hs (α, T₁, T₂) u.val) := by
  have hsalted := BitPackedDoubleTabulation.isKWiseIndependentHash_evalSalted_of_goodTop
    (M_out := b_char) (s_max := 2 ^ b_char) le_rfl hcovIn hgood
  let shiftSalt : W_set × Fin L → Fin (2 ^ b_char) × W_set :=
    fun p => (⟨sStart + p.2.val, (Nat.add_lt_add_left p.2.isLt sStart).trans_le hs⟩, p.1)
  have hshiftInj : Function.Injective shiftSalt := by
    rintro ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ heq
    obtain ⟨hsEq, huEq⟩ := Prod.mk.inj heq
    exact Prod.ext huEq (Fin.ext (Nat.add_left_cancel (congrArg Fin.val hsEq)))
  have hshift := (hsalted.comp hshiftInj).mono
    (by simp [Nat.mul_comm] : k * Fintype.card (Fin L) ≤ L * k)
  have hpack := hshift.curry.map_equiv (limbsEquivFin b_char L hb)
  have hmod := hpack.mod_two_pow hcovOut
  convert hmod using 1
  funext T₂ u
  apply Fin.ext
  dsimp only [evalMultiLimb, limbsEquivFin, Equiv.coe_fn_mk, shiftSalt]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- Runtime input record for `evalMultiLimbGenProg`. -/
structure MultiLimbInput where
  /-- Double-tabulation hash configuration. -/
  hp : BitPackedDoubleTabulation.HashParams
  /-- Word base address of the serialized double-tabulation seed. -/
  sBase : ℕ
  /-- Input key word passed to each salted hash evaluation. -/
  uVal : ℕ
  /-- Starting salt index (`sStart .. sStart + limbs - 1`). -/
  sStart : ℕ
  /-- Number of consecutive salted limbs `L` evaluated and packed. -/
  limbs : ℕ
  /-- Requested output bit-width `sOut` (`< w`). -/
  sOut : ℕ

/-- Faithful 21-word register encoding of `MultiLimbInput`:
* words `0..15`: `hp` (`BitPackedDoubleTabulation.HashParams`, see
  `BitPackedDoubleTabulation.mkHashParams` for its 16-word sublayout),
* word `16`: `sBase` (seed base address),
* word `17`: `uVal` (input key word),
* word `18`: `sStart` (starting salt index),
* word `19`: `limbs` (limb count `L`),
* word `20`: `sOut` (requested output bit-width). -/
word_enc_structure encMultiLimbInput : MultiLimbInput where
  hp : (Function.Embedding.refl BitPackedDoubleTabulation.HashParams),
  sBase : wordWords,
  uVal : wordWords,
  sStart : wordWords,
  limbs : wordWords,
  sOut : wordWords

/-- Safety precondition for `evalMultiLimbGenProg` on a `w`-bit Word RAM. -/
structure MultiLimbPre (w : ℕ) (d : MultiLimbInput) (s : Memory.State) : Prop where
  /-- Hash parameter and seed-footprint word-fit invariant. -/
  hashEnv : BitPackedDoubleTabulation.HashEnv w d.hp d.sBase
  /-- Stage-1 multiplier word `s.mem d.sBase` fits in `w₀ - 1` bits. -/
  alphaLe : s.mem d.sBase ≤ BitPackedDoubleTabulation.hpMaskM d.hp
  /-- Input key `d.uVal` fits in `w₀` bits. -/
  keyLe : d.uVal ≤ (BitPackedDoubleTabulation.hpMaskM d.hp <<< 1) + 1
  /-- Requested output bit-width `d.sOut` is strictly below the word width `w`. -/
  sOutLt : d.sOut < w
  /-- Consecutive salts `d.sStart .. d.sStart + d.limbs - 1` lie below `2 ^ b_char`. -/
  saltsLe : d.sStart + d.limbs ≤ BitPackedDoubleTabulation.hpPowB d.hp
  /-- Total limb bit count `d.limbs * b_char` fits in a `w`-bit word. -/
  totalBitsFit : Fits w (d.limbs * BitPackedDoubleTabulation.hpBChar d.hp)

private structure MultiLimbEnv where
  hp : BitPackedDoubleTabulation.HashParams
  sBase : ℕ
  uVal : ℕ
  sStart : ℕ
  sOut : ℕ

private word_enc_structure encMultiLimbEnv : MultiLimbEnv where
  hp : (Function.Embedding.refl BitPackedDoubleTabulation.HashParams),
  sBase : wordWords,
  uVal : wordWords,
  sStart : wordWords,
  sOut : wordWords

private structure MultiLimbState where
  idx : ℕ
  acc : ℕ

private word_enc_structure encMultiLimbState : MultiLimbState where
  idx : wordWords,
  acc : wordWords

private instance : WordEncoding MultiLimbState := ⟨2, encMultiLimbState⟩

private def evalMultiLimbStep (p : MultiLimbEnv × MultiLimbState) :
    Memory.Prog MultiLimbState := do
  let env := p.1
  let st := p.2
  let sVal ← pure (env.sStart + st.idx)
  let limb ← BitPackedDoubleTabulation.evalGenProg (env.hp, ((env.sBase, sVal), env.uVal))
  let bChar ← pure (BitPackedDoubleTabulation.hpBChar env.hp)
  let maskB ← pure (BitPackedDoubleTabulation.hpMaskB env.hp)
  let sh ← pure (st.idx * bChar)
  let idxNext ← pure (st.idx + 1)
  let zeroV ← pure 0
  let rem ← if sh < env.sOut then pure (env.sOut - sh) else pure zeroV
  let accNext ← MaskedLimbInsert.insertMaskedLimbProg ⟨bChar, maskB, rem, sh, st.acc, limb⟩
  pure ⟨idxNext, accNext⟩

private structure MultiLimbStepPre (w : ℕ) (p : MultiLimbEnv × MultiLimbState)
    (s : Memory.State) : Prop where
  evalPre : BitPackedDoubleTabulation.EvalGenPre w
    (p.1.hp, ((p.1.sBase, p.1.sStart + p.2.idx), p.1.uVal)) s
  sOutLt : p.1.sOut < w
  shiftFit : Fits w (p.2.idx * BitPackedDoubleTabulation.hpBChar p.1.hp)
  idxNextFit : Fits w (p.2.idx + 1)

private theorem memoryCost_evalMultiLimbStep (p : MultiLimbEnv × MultiLimbState)
    (s : Memory.State) :
    memoryCost (evalMultiLimbStep p) s =
      1 + 2 * BitPackedDoubleTabulation.hpD p.1.hp *
        (BitPackedDoubleTabulation.hpCTab p.1.hp + 2) := by
  unfold evalMultiLimbStep
  simp only [pure_bind, memoryCost_bind', BitPackedDoubleTabulation.memoryCost_evalGenProg]
  split_ifs <;>
    simp only [memoryCost_bind', memoryCost_pure,
      MaskedLimbInsert.memoryCost_insertMaskedLimbProg, Nat.add_zero]

private theorem memoryCost_evalMultiLimbStep_pos (p : MultiLimbEnv × MultiLimbState)
    (s : Memory.State) :
    1 ≤ memoryCost (evalMultiLimbStep p) s := by
  rw [memoryCost_evalMultiLimbStep]
  omega

private theorem realizes_evalMultiLimbStep :
    Realizes .exact evalMultiLimbStep
      (appendWords encMultiLimbEnv encMultiLimbState) encMultiLimbState
      MultiLimbStepPre (fun _ _ => 0) := by
  unfold evalMultiLimbStep
  realize [BitPackedDoubleTabulation.realizesBounded_evalGen.toRealizes,
    MaskedLimbInsert.realizesBounded_insertMaskedLimb.toRealizes]
  all_goals
    rcases d with ⟨⟨hp, sBase, uVal, sStart, sOut⟩, ⟨idx, acc⟩⟩
    obtain ⟨hevalPre, hsOutLt, hshFit, hidxNext⟩ := h
    obtain ⟨henv, hαLe, hsLt, huLe⟩ := hevalPre
    obtain ⟨w₀, R, c_tab, d_par, b_char, M_out, hw, hw₀, hw₀Le, hbLt, hMLe, htopLt, hbotLt,
      hc1, hdLt, hfitSp, rfl⟩ := henv
    simp only [BitPackedDoubleTabulation.hpBChar_mk, BitPackedDoubleTabulation.hpPowB_mk,
      BitPackedDoubleTabulation.hpMaskB_mk] at *
    first
    | exact hsLt.trans (Nat.pow_lt_pow_right Nat.one_lt_two hbLt)
    | exact ⟨⟨w₀, R, c_tab, d_par, b_char, M_out, hw, hw₀, hw₀Le, hbLt, hMLe, htopLt, hbotLt,
        hc1, hdLt, hfitSp, rfl⟩, hαLe, hsLt, huLe⟩
    | exact hshFit
    | exact hidxNext
    | exact ⟨rfl, hbLt.le, fun hpos => by
        dsimp only at hpos ⊢
        omega⟩
    | omega

private def rawLimb (env : MultiLimbEnv) (s : Memory.State) (i : ℕ) : ℕ :=
  (Memory.spec 0).clientResult s
    (BitPackedDoubleTabulation.evalGenProg (env.hp, ((env.sBase, env.sStart + i), env.uVal)))

private theorem evalMultiLimbStep_eval {bChar : ℕ} (env : MultiLimbEnv)
    (hbEq : BitPackedDoubleTabulation.hpBChar env.hp = bChar)
    (hmaskEq : BitPackedDoubleTabulation.hpMaskB env.hp = 2 ^ bChar - 1)
    (st : MultiLimbState) (s : Memory.State) :
    (Memory.spec 0).clientState s (evalMultiLimbStep (env, st)) = s ∧
    (Memory.spec 0).clientResult s (evalMultiLimbStep (env, st)) =
      ⟨st.idx + 1,
        st.acc ^^^ ((rawLimb env s st.idx &&& reducedOutMask bChar env.sOut st.idx) <<<
          reducedOutShift bChar env.sOut st.idx)⟩ := by
  unfold evalMultiLimbStep
  simp only [pure_bind]
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
    BitPackedDoubleTabulation.clientState_evalGenProg, hbEq, hmaskEq]
  split_ifs with hsh
  · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
      MaskedLimbInsert.clientState_insertMaskedLimbProg,
      MaskedLimbInsert.clientResult_insertMaskedLimbProg, StateTransitionSpec.clientState_pure,
      StateTransitionSpec.clientResult_pure]
    exact ⟨rfl, congrArg (MultiLimbState.mk (st.idx + 1))
      (MaskedLimbInsert.insertMaskedLimb_eq_xor_reducedOut fun _ => rfl)⟩
  · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
      MaskedLimbInsert.clientState_insertMaskedLimbProg,
      MaskedLimbInsert.clientResult_insertMaskedLimbProg, StateTransitionSpec.clientState_pure,
      StateTransitionSpec.clientResult_pure]
    refine ⟨rfl, congrArg (MultiLimbState.mk (st.idx + 1)) ?_⟩
    have hzero : env.sOut - st.idx * bChar = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hsh)
    simpa only [hzero, rawLimb] using
      MaskedLimbInsert.insertMaskedLimb_eq_xor_reducedOut (c := bChar) (b' := env.sOut)
        (m := st.idx) (sh := st.idx * bChar) (acc := st.acc) (limb := rawLimb env s st.idx)
        fun _ => rfl

private theorem multiLimbLoop_safe {w : ℕ} {d : MultiLimbInput} {s : Memory.State}
    (hpre : MultiLimbPre w d s) :
    iterationSafe evalMultiLimbStep MultiLimbStepPre w
      ⟨d.hp, d.sBase, d.uVal, d.sStart, d.sOut⟩ d.limbs ⟨0, 0⟩ s := by
  obtain ⟨w₀, R, c_tab, d_par, b_char, M_out, hw, hw₀, hw₀Le, hbLt, hMLe, htopLt, hbotLt,
    hc1, hdLt, hfitSp, hhp⟩ := hpre.hashEnv
  let env : MultiLimbEnv := ⟨d.hp, d.sBase, d.uVal, d.sStart, d.sOut⟩
  have hbEq : BitPackedDoubleTabulation.hpBChar env.hp = b_char := by simp [env, hhp]
  have hmaskEq : BitPackedDoubleTabulation.hpMaskB env.hp = 2 ^ b_char - 1 := by simp [env, hhp]
  have hpowEq : BitPackedDoubleTabulation.hpPowB env.hp = 2 ^ b_char := by simp [env, hhp]
  refine iterationSafe_of_stepInv evalMultiLimbStep MultiLimbStepPre w env
    (fun rem st t => st.idx + rem = d.limbs ∧ t = s)
    (fun rem st t ⟨hsum, ht⟩ => ?_) ⟨Nat.zero_add _, rfl⟩
  subst t
  have hsLt : d.sStart + st.idx < BitPackedDoubleTabulation.hpPowB d.hp := by
    have := hpre.saltsLe
    omega
  have hshFit : Fits w (st.idx * BitPackedDoubleTabulation.hpBChar d.hp) :=
    hpre.totalBitsFit.of_le (Nat.mul_le_mul_right _ (by omega))
  have hidxFit : Fits w (st.idx + 1) := by
    have := hpre.saltsLe
    rw [show BitPackedDoubleTabulation.hpPowB d.hp = 2 ^ b_char from hpowEq] at this
    exact (by omega : st.idx + 1 ≤ 2 ^ b_char).trans_lt
      (Nat.pow_lt_pow_right Nat.one_lt_two hbLt)
  obtain ⟨hst, hres⟩ := evalMultiLimbStep_eval env hbEq hmaskEq st s
  refine ⟨⟨⟨hpre.hashEnv, hpre.alphaLe, hsLt, hpre.keyLe⟩, hpre.sOutLt, hshFit, hidxFit⟩,
    ?_, hst⟩
  rw [hres]
  dsimp only
  omega

private def evalMultiLimbLoop (p : (MultiLimbEnv × MultiLimbState) × ℕ) :
    Memory.Prog MultiLimbState :=
  iterate evalMultiLimbStep p.1.1 p.2 p.1.2

private theorem realizes_evalMultiLimbLoop :
    Realizes .exact evalMultiLimbLoop
      (appendWords (appendWords encMultiLimbEnv encMultiLimbState) wordWords) encMultiLimbState
      (fun w p s => iterationSafe evalMultiLimbStep MultiLimbStepPre w p.1.1 p.2 p.1.2 s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ encMultiLimbEnv encMultiLimbState
    realizes_evalMultiLimbStep memoryCost_evalMultiLimbStep_pos

/-- Parameter-free `Memory.Prog` multi-limb double-tabulation evaluator assembling `d.limbs`
consecutive salted evaluations (`d.sStart .. d.sStart + d.limbs - 1`) into a `d.sOut`-bit
output word. -/
def evalMultiLimbGenProg (d : MultiLimbInput) : Memory.Prog ℕ := do
  let zeroV ← pure 0
  let res ← evalMultiLimbLoop
    ((⟨d.hp, d.sBase, d.uVal, d.sStart, d.sOut⟩, ⟨zeroV, zeroV⟩), d.limbs)
  pure res.acc

/-- Specialized `Memory.Prog` multi-limb double-tabulation evaluator at concrete parameters
`(w, w₀, R, c_tab, d, b_char)`. -/
abbrev evalMultiLimbProg (w w₀ R c_tab d b_char sBase uVal sStart L sOut : ℕ) :
    Memory.Prog ℕ :=
  evalMultiLimbGenProg
    ⟨BitPackedDoubleTabulation.mkHashParams w w₀ R c_tab d b_char b_char,
      sBase, uVal, sStart, L, sOut⟩

/-- `evalMultiLimbGenProg` is read-only and leaves any memory state `s` unchanged. -/
theorem clientState_evalMultiLimbGenProg (d : MultiLimbInput) (s : Memory.State) :
    (Memory.spec 0).clientState s (evalMultiLimbGenProg d) = s := by
  have hstep : ∀ (st : MultiLimbState) (t : Memory.State),
      (Memory.spec 0).clientState t
        (evalMultiLimbStep (⟨d.hp, d.sBase, d.uVal, d.sStart, d.sOut⟩, st)) = t := fun st t => by
    unfold evalMultiLimbStep
    simp only [pure_bind]
    rw [StateTransitionSpec.clientState_bind, BitPackedDoubleTabulation.clientState_evalGenProg]
    split_ifs <;>
      rw [StateTransitionSpec.clientState_bind,
        MaskedLimbInsert.clientState_insertMaskedLimbProg] <;>
      rfl
  unfold evalMultiLimbGenProg evalMultiLimbLoop
  simp only [pure_bind]
  rw [StateTransitionSpec.clientState_bind,
    clientState_iterate_eq_of evalMultiLimbStep _ hstep d.limbs ⟨0, 0⟩ s]
  rfl

/-- When `hpMaskB d.hp = 2 ^ hpBChar d.hp - 1`, `evalMultiLimbGenProg d` returns a word strictly
below `2 ^ d.sOut`. -/
theorem clientResult_evalMultiLimbGenProg_lt {d : MultiLimbInput} {s : Memory.State}
    (hmask : BitPackedDoubleTabulation.hpMaskB d.hp =
      2 ^ BitPackedDoubleTabulation.hpBChar d.hp - 1) :
    (Memory.spec 0).clientResult s (evalMultiLimbGenProg d) < 2 ^ d.sOut := by
  unfold evalMultiLimbGenProg evalMultiLimbLoop
  simp only [pure_bind]
  have hinv := iterate_invariant_of evalMultiLimbStep ⟨d.hp, d.sBase, d.uVal, d.sStart, d.sOut⟩
    (fun _ st t => st.acc = packLimbs (BitPackedDoubleTabulation.hpBChar d.hp) st.idx
      (rawLimb ⟨d.hp, d.sBase, d.uVal, d.sStart, d.sOut⟩ s) &&& (2 ^ d.sOut - 1) ∧ t = s)
    (fun _ st t ⟨hacc, ht⟩ => by
      subst t
      obtain ⟨hst, hres⟩ := evalMultiLimbStep_eval
        ⟨d.hp, d.sBase, d.uVal, d.sStart, d.sOut⟩ rfl hmask st s
      rw [hres, hst]
      exact ⟨by rw [hacc, ← packLimbs_and_mask_succ], rfl⟩)
    (n := d.limbs) (a := ⟨0, 0⟩) (s := s) ⟨by simp [packLimbs], rfl⟩
  rw [StateTransitionSpec.clientResult_bind,
    show (Memory.spec 0).clientState s
      (iterate evalMultiLimbStep ⟨d.hp, d.sBase, d.uVal, d.sStart, d.sOut⟩ d.limbs ⟨0, 0⟩) = s from
      hinv.2,
    StateTransitionSpec.clientResult_pure, hinv.1]
  exact Nat.and_two_pow_sub_one_lt _ _

/-- Uniform width-free (`¬ReadsWidth`, zero auxiliary local work) `Realizes .exact` Word-RAM
certificate for `evalMultiLimbGenProg` under `MultiLimbPre`, bounding deterministic instructions
linearly in the exact memory charge `L * (1 + 2 * d * (c_tab + 2))` plus `1`. -/
theorem realizes_evalMultiLimbGen :
    Realizes .exact evalMultiLimbGenProg
      encMultiLimbInput (WordEncoding.encode (α := ℕ))
      MultiLimbPre (fun _ _ => 0) := by
  unfold evalMultiLimbGenProg
  realize [realizes_evalMultiLimbLoop]
  exact multiLimbLoop_safe h

private theorem evalMultiLimbLoop_framedTriple {w : ℕ} {d : MultiLimbInput} {s : Memory.State}
    (hpre : MultiLimbPre w d s)
    (hfr : d.sBase + BitPackedDoubleTabulation.space w
      (BitPackedDoubleTabulation.hpCTab d.hp) (BitPackedDoubleTabulation.hpD d.hp)
      (BitPackedDoubleTabulation.hpBChar d.hp) (BitPackedDoubleTabulation.hpMOut d.hp) ≤
        s.frontier) :
    let env : MultiLimbEnv := ⟨d.hp, d.sBase, d.uVal, d.sStart, d.sOut⟩
    Memory.FramedTriple w s
      (iterate evalMultiLimbStep env d.limbs ⟨0, 0⟩)
      (d.limbs * (1 + 2 * BitPackedDoubleTabulation.hpD d.hp *
        (BitPackedDoubleTabulation.hpCTab d.hp + 2)))
      ∅ fun res t =>
        res = ⟨d.limbs,
          packLimbs (BitPackedDoubleTabulation.hpBChar d.hp) d.limbs (rawLimb env s) &&&
            (2 ^ d.sOut - 1)⟩ ∧
        t = s := by
  intro env
  set bChar := BitPackedDoubleTabulation.hpBChar d.hp
  obtain ⟨w₀, R, c_tab, d_par, b_char, M_out, hw, _, _, _, _, _, _, _, _, _, hhp⟩ := hpre.hashEnv
  have hmaskEq : BitPackedDoubleTabulation.hpMaskB d.hp = 2 ^ bChar - 1 := by
    simp [bChar, hhp]
  refine (Memory.FramedTriple.iterate (w := w) (s := s)
    (c := 1 + 2 * BitPackedDoubleTabulation.hpD d.hp * (BitPackedDoubleTabulation.hpCTab d.hp + 2))
    (S := ∅) (body := evalMultiLimbStep) (safe := fun _ _ _ => True)
    (d := env) (n := d.limbs) (a₀ := ⟨0, 0⟩)
    (fun k st t =>
      st = ⟨k, packLimbs bChar k (rawLimb env s) &&& (2 ^ d.sOut - 1)⟩ ∧ t = s)
    ⟨by simp [packLimbs], rfl⟩
    (fun k hk st t ⟨hst, ht⟩ _ => by
      subst st t
      have hsLt : d.sStart + k < BitPackedDoubleTabulation.hpPowB d.hp := by
        have := hpre.saltsLe
        omega
      have hvh : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (evalMultiLimbStep
            (env, ⟨k, packLimbs bChar k (rawLimb env s) &&& (2 ^ d.sOut - 1)⟩))) := by
        unfold evalMultiLimbStep
        simp only [pure_bind]
        rw [validHistory_bind']
        refine ⟨BitPackedDoubleTabulation.validHistory_evalGenProg hhp hw
          (by simpa only [hhp, BitPackedDoubleTabulation.hpPowB_mk] using hsLt)
          (by simpa only [bChar, hhp, BitPackedDoubleTabulation.hpCTab_mk,
            BitPackedDoubleTabulation.hpD_mk, BitPackedDoubleTabulation.hpBChar_mk,
            BitPackedDoubleTabulation.hpMOut_mk] using hfr),
          ?_⟩
        rw [BitPackedDoubleTabulation.clientState_evalGenProg]
        split_ifs <;>
        · rw [validHistory_bind']
          exact ⟨MaskedLimbInsert.validHistory_insertMaskedLimbProg _ _ _, trivial⟩
      obtain ⟨hstStep, hresStep⟩ := evalMultiLimbStep_eval env rfl hmaskEq
        ⟨k, packLimbs bChar k (rawLimb env s) &&& (2 ^ d.sOut - 1)⟩ s
      refine ⟨trivial, Memory.FramedTriple.of_readOnly hvh hstStep ?_
        (memoryCost_evalMultiLimbStep _ s).le⟩
      rw [hresStep, ← packLimbs_and_mask_succ])
    (fun _ _ h _ => h)).2.mono (Nat.mul_comm _ _).le fun _ _ h => h

/-- Read-only `Memory.FramedTriple` specification (empty frame `∅`, admissibility, memory charge
bound `L * (1 + 2 * d * (c_tab + 2))`, unchanged state `t = s`) for `evalMultiLimbProg`, proving
exact return equality with `evalMultiLimb` under `0 < w₀`, `SeedRep`, `MultiLimbPre`, and
`sBase + space ≤ s.frontier`. -/
theorem evalMultiLimbProg_spec {U w w₀ R c_tab d b_char sBase sStart L sOut : ℕ}
    {θ : BitPackedDoubleTabulation.Seed w₀ c_tab d b_char b_char} {s : Memory.State}
    (hw₀ : 0 < w₀)
    (hrep : BitPackedDoubleTabulation.SeedRep sBase w w₀ c_tab d b_char b_char θ s.mem)
    (u : Fin U)
    (hpre : MultiLimbPre w
      ⟨BitPackedDoubleTabulation.mkHashParams w w₀ R c_tab d b_char b_char,
        sBase, u.val, sStart, L, sOut⟩ s)
    (hfr : sBase + BitPackedDoubleTabulation.space w c_tab d b_char b_char ≤ s.frontier) :
    Memory.FramedTriple w s
      (evalMultiLimbProg w w₀ R c_tab d b_char sBase u.val sStart L sOut)
      (L * (1 + 2 * d * (c_tab + 2))) ∅
      fun r t =>
        r = (evalMultiLimb U w₀ R c_tab d b_char sStart L sOut hpre.saltsLe θ u).val ∧
        t = s := by
  have hloop := evalMultiLimbLoop_framedTriple hpre hfr
  dsimp only [BitPackedDoubleTabulation.hpD_mk, BitPackedDoubleTabulation.hpCTab_mk,
    BitPackedDoubleTabulation.hpBChar_mk] at hloop
  unfold evalMultiLimbProg evalMultiLimbGenProg evalMultiLimbLoop
  simp only [pure_bind]
  framed_triple
  refine ⟨congrArg (· &&& (2 ^ sOut - 1)) (packLimbs_congr fun i hi => ?_), rfl⟩
  simp only [hi, ↓reduceDIte, rawLimb]
  have hsLt : sStart + i < 2 ^ b_char := (Nat.add_lt_add_left hi sStart).trans_le hpre.saltsLe
  exact (BitPackedDoubleTabulation.evalProg_spec (U := U) (R := R) hw₀ le_rfl hrep
    ⟨sStart + i, hsLt⟩ u).1

/-- Exact memory charge of `evalMultiLimbProg`: `L * (1 + 2 * d * (c_tab + 2))` for any memory
state `s`. -/
theorem memoryCost_evalMultiLimbProg (w w₀ R c_tab d b_char sBase uVal sStart L sOut : ℕ)
    (s : Memory.State) :
    memoryCost (evalMultiLimbProg w w₀ R c_tab d b_char sBase uVal sStart L sOut) s =
      L * (1 + 2 * d * (c_tab + 2)) := by
  let env : MultiLimbEnv :=
    ⟨BitPackedDoubleTabulation.mkHashParams w w₀ R c_tab d b_char b_char,
      sBase, uVal, sStart, sOut⟩
  have hstep (st : MultiLimbState) (t : Memory.State) :
      memoryCost (evalMultiLimbStep (env, st)) t = 1 + 2 * d * (c_tab + 2) := by
    simpa [env] using memoryCost_evalMultiLimbStep (env, st) t
  unfold evalMultiLimbProg evalMultiLimbGenProg evalMultiLimbLoop
  simp only [pure_bind]
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero,
    memoryCost_iterate_eq_of evalMultiLimbStep (1 + 2 * d * (c_tab + 2)) env hstep L ⟨0, 0⟩ s,
    Nat.mul_comm]

end Cslib.DataStructure.HashFamily.WordRAM.MultiLimbDoubleTabulation

end
