/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime
public import CslibFrontier.Crypto.Protocols.FAEST.Conversion
public import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.NormNum

/-!
# Shared test fixtures for `AnonymousToken` polytime and ROM bridge suites

Provides concrete collision-resistant word hashes, constant-query PPT and cost bounds, trivial
check relations, and the non-rejecting two-challenge word MAC check relation (`wordMACCheckRel`)
shared across `CslibFrontierTests/Crypto/AnonymousToken*` regression modules:

* `idHash`, `computableInPolyTime_idHash`, and `collisionResistant_idHash`;
* `isOraclePPTOn_constQuery` and `isCostBounded_constQuery` for constant-input oracle queries;
* `chalEmptyCheckRel` and `rejectAllCheckRel` with polynomial-time decidability witnesses;
* `xorBits`, `macChalToIdx`, `macPreMsgDecoder`, `wordMACCheckRel`, and its uniform PPT,
  `ε_rel = 1 / 4` soundness, and honest completeness lemmas.
-/

public section

namespace CslibFrontierTests.Crypto.AnonymousTokenTestSupport

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken Cslib.Crypto.Protocols.VOLE
open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Identity keyed word hash mapping every `(k, m)` to `m`, which is trivially
collision-resistant. -/
@[expose] def idHash (_ m : List Bool) : List Bool := m

/-- `idHash` is computable in polynomial time. -/
theorem computableInPolyTime_idHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => idHash p.1 p.2)
      (encProd encBits encBits) encBits :=
  ComputableInPolyTime.snd _ _

/-- `idHash` is collision-resistant (`m₁ ≠ m₂` contradicts `idHash k m₁ = idHash k m₂`). -/
theorem collisionResistant_idHash : CollisionResistant idHash := by
  refine CollisionResistantOn.of_negligible fun adv _ => ?_
  have hfalse : ∀ n k m₁ m₂, isCollision idHash (fun _ _ => true) n k m₁ m₂ = false := by
    intro n k m₁ m₂
    by_contra h
    rw [Bool.not_eq_false, isCollision_eq_true_iff] at h
    exact h.2.2.1 h.2.2.2
  have hzero : (fun n => Game.succProbability
      (ProbComp.eval (collisionGame idHash (fun _ _ => true) adv n))) = fun _ => 0 := by
    funext n
    simp only [Game.succProbability, collisionGame, hfalse, ProbComp.eval_bind, ProbComp.eval_pure]
    rw [Cslib.Probability.PMF.bind_apply_of_forall _ fun _ =>
      Cslib.Probability.PMF.bind_apply_of_forall _ fun _ => rfl]
    simp
  simpa only [hzero] using negligible_zero

/-- A single `List.take k` query with constant channel `op` and constant argument `arg` is
uniform strict oracle PPT over any finite operation type `Operation`. -/
theorem isOraclePPTOn_constQuery {Operation α : Type} [DecidableEq Operation] [Finite Operation]
    {encIn : α ↪ List Bool} (op : Operation) (arg : List Bool) (k : ℕ) :
    IsOraclePPTOn (Operation := Operation) encIn encBits
      (fun _ : α =>
        List.take k <$>
          ProbOracleComp.query (spec := fun _ : Operation × List Bool => List Bool) (op, arg)) :=
  IsOraclePPTOn.query_take op (ComputableInPolyTime.const arg) (ComputableInPolyTime.const k)

/-- A single `List.take k` query on `(op, arg)` has query cost bounded by `cost (op, arg)`. -/
theorem isCostBounded_constQuery {Operation : Type} (cost : Operation × List Bool → ℕ)
    (op : Operation) (arg : List Bool) (k : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (List.take k <$>
        ProbOracleComp.query (spec := fun _ : Operation × List Bool => List Bool) (op, arg))
      (cost (op, arg)) := by
  rw [OracleComp.isCostBounded_map_iff]
  simpa [ProbOracleComp.query] using
    (ProbOracleComp.isCostBounded_query (cost := cost) (op, arg))

/-- Toy VOLE-in-the-head check relation accepting only the empty challenge `[]`. -/
@[expose] def chalEmptyCheckRel (_ : ℕ) (_ _ : List Bool) (_ : Fin 2 → List Bool)
    (_ _ chal : List Bool) : Bool :=
  decide (chal = [])

/-- `chalEmptyCheckRel` under the token statement/column encoding (`encPi encBits`) is
computable in polynomial time. -/
theorem computableInPolyTime_chalEmptyCheckRelToken :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × (Fin 2 → List Bool) ×
          List Bool × List Bool × List Bool =>
        match p with
        | (n, ck, stmt, cols, uVec, preMsg, chal) =>
          chalEmptyCheckRel n ck stmt cols uVec preMsg chal)
      (encProd encUnary (encProd encBits (encProd encBits
        (encProd (encPi encBits) encVOLECheckTail))))
      encBool := by
  have hchal :
      ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × (Fin 2 → List Bool) ×
            List Bool × List Bool × List Bool =>
          match p with
          | (_, _, _, _, _, _, chal) => chal)
        (encProd encUnary (encProd encBits (encProd encBits
          (encProd (encPi encBits) encVOLECheckTail))))
        encBits :=
    ComputableInPolyTime.snd _ _ |>.comp (ComputableInPolyTime.snd _ _)
      |>.comp (ComputableInPolyTime.snd _ _) |>.comp (ComputableInPolyTime.snd _ _)
      |>.comp (ComputableInPolyTime.snd _ _) |>.comp (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.decide_eq' hchal (ComputableInPolyTime.const [])

/-- `chalEmptyCheckRel` under the conservation statement/column encoding (`encWordCols 2`) is
computable in polynomial time. -/
theorem computableInPolyTime_chalEmptyCheckRelCons :
    ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        chalEmptyCheckRel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols 2) encVOLECheckTail)))
      encBool := by
  have hchal :
      ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool × (Fin 2 → List Bool) ×
            List Bool × List Bool × List Bool =>
          match p with
          | (_, _, _, _, _, chal) => chal)
        (encProd encParamInput (encProd encBits (encProd (encWordCols 2) encVOLECheckTail)))
        encBits :=
    ComputableInPolyTime.snd _ _ |>.comp (ComputableInPolyTime.snd _ _)
      |>.comp (ComputableInPolyTime.snd _ _) |>.comp (ComputableInPolyTime.snd _ _)
      |>.comp (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.decide_eq' hchal (ComputableInPolyTime.const [])

/-- Constantly false VOLE-in-the-head check relation used to check the `ε_rel = 0` boundary. -/
@[expose] def rejectAllCheckRel (_ : ℕ) (_ _ : List Bool) (_ : Fin 2 → List Bool)
    (_ _ _ : List Bool) : Bool :=
  false

/-- Componentwise XOR of two bit strings truncated/padded to `width` bits via `normWordBits`. -/
@[expose] def xorBits (width : ℕ) (a b : List Bool) : List Bool :=
  (normWordBits width a).zipWith Bool.xor (normWordBits width b)

/-- `xorBits width` on encoded `BitString width` inputs agrees with vector addition `+`. -/
theorem xorBits_encBitString (width : ℕ) (x y : BitString width) :
    xorBits width (encBitString width x) (encBitString width y) = encBitString width (x + y) := by
  rw [xorBits, normWordBits_encBitString, normWordBits_encBitString]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp [encBitString_apply, Pi.add_apply, Bool.add_eq_xor]

/-- `xorBits width raw (encBitString width y)` normalizes `raw` to `BitString.ofList width raw`
and adds `y`. -/
theorem xorBits_left_encBitString (width : ℕ) (raw : List Bool) (y : BitString width) :
    xorBits width raw (encBitString width y) =
      encBitString width (BitString.ofList width raw + y) := by
  rw [xorBits, normWordBits_eq_encBitString, normWordBits_encBitString]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp [encBitString_apply, Pi.add_apply, Bool.add_eq_xor]

/-- `xorBits` is computable in polynomial time whenever `width`, `a`, and `b` are. -/
theorem computableInPolyTime_xorBits {α : Type} {encIn : α ↪ List Bool}
    {width : α → ℕ} {a b : α → List Bool}
    (hw : ComputableInPolyTime width encIn encUnary)
    (ha : ComputableInPolyTime a encIn encBits)
    (hb : ComputableInPolyTime b encIn encBits) :
    ComputableInPolyTime (fun x => xorBits (width x) (a x) (b x)) encIn encBits :=
  ComputableInPolyTime.bitsZipWithInput Bool.xor
    (computableInPolyTime_normWordBits hw ha)
    (computableInPolyTime_normWordBits hw hb)

/-- Decode the first two bits of `w` into a VOLE index in `Fin (2 ^ 2)`. -/
@[expose] def macChalToIdx (_ : ℕ) (w : List Bool) : Fin (2 ^ 2) :=
  ⟨(if w.getD 0 false then 1 else 0) + 2 * (if w.getD 1 false then 1 else 0), by
    cases w.getD 0 false <;> cases w.getD 1 false <;> decide⟩

/-- Inverting `BitString.equivFin 2` on `wordChalToIdxBit 2 _ macChalToIdx n delta` recovers
`delta`. -/
theorem equivFin_symm_macChalToIdx (n : ℕ) (delta : BitString 2) :
    (BitString.equivFin 2).symm (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta) =
      delta := by
  ext j
  rw [BitString.equivFin_symm_apply]
  have h0 : (encBitString 2 delta).getD 0 false = delta 0 := rfl
  have h1 : (encBitString 2 delta).getD 1 false = delta 1 := rfl
  dsimp only [wordChalToIdxBit, macChalToIdx]
  rw [h0, h1]
  rcases j with ⟨_ | _ | j, hj⟩
  · rw [show (⟨0, hj⟩ : Fin 2) = 0 from Fin.ext rfl]
    cases delta 0 <;> cases delta 1 <;> decide
  · rw [show (⟨0 + 1, hj⟩ : Fin 2) = 1 from Fin.ext rfl]
    cases delta 0 <;> cases delta 1 <;> decide
  · omega

/-- `macChalToIdx` is computable in polynomial time. -/
theorem computableInPolyTime_macChalToIdx :
    ComputableInPolyTime (fun p : ℕ × List Bool => macChalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ 2))) := by
  let g : Bool × Bool → Fin (2 ^ 2) := fun b =>
    ⟨(if b.1 then 1 else 0) + 2 * (if b.2 then 1 else 0), by
      cases b.1 <;> cases b.2 <;> decide⟩
  have hg : ComputableInPolyTime g (encProd encBool encBool) (encFinEnum (Fin (2 ^ 2))) :=
    ComputableInPolyTime.of_finite g
  have hbits :
      ComputableInPolyTime (fun p : ℕ × List Bool => (p.2.getD 0 false, p.2.getD 1 false))
        encParamInput (encProd encBool encBool) := by
    have hp2 : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) encParamInput encBits :=
      ComputableInPolyTime.snd _ _
    exact (ComputableInPolyTime.bitsGetDWithInput hp2 (ComputableInPolyTime.const 0) false).prod
      (ComputableInPolyTime.bitsGetDWithInput hp2 (ComputableInPolyTime.const 1) false)
  simpa only [Function.comp_def, g, macChalToIdx] using hg.comp hbits

/-- Total decoder for two-column MAC check pre-messages `(p0, p1, wit)`. -/
@[expose] def macPreMsgDecoder : Decoder (encProd (encProd encBits encBits) encBits) :=
  Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits

/-- Non-rejecting word-level two-challenge MAC check compiler verifying `rel n ck stmtW w` and
matching `cols 0`, `cols 1` against one-time VOLE correlations `p0`, `p1` with shift `dCorr`. -/
@[expose] def wordMACCheckRel (rowLen : ℕ → ℕ)
    (rel : ℕ → List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (ck stmtW : List Bool) (cols : Fin 2 → List Bool)
    (dCorr preMsg chal : List Bool) : Bool :=
  let ((p0, p1), wit) := macPreMsgDecoder.decode preMsg
  let w := normWordBits (rowLen n) wit
  let x := xorBits (rowLen n) dCorr w
  rel n ck stmtW w &&
    decide (normWordBits (rowLen n) (cols 0) =
      if chal.getD 0 false then xorBits (rowLen n) p0 x else normWordBits (rowLen n) p0) &&
    decide (normWordBits (rowLen n) (cols 1) =
      if chal.getD 1 false then xorBits (rowLen n) p1 x else normWordBits (rowLen n) p1)

/-- `wordMACCheckRel` under conservation encodings (`encWordCols 2`) is computable in polynomial
time whenever `rowLen` and `rel` are. -/
theorem computableInPolyTime_wordMACCheckRelCons (rowLen : ℕ → ℕ)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (rel : ℕ → List Bool → List Bool → List Bool → Bool)
    (hrel : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool => rel p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd encParamInput (encProd encBits encBits)) encBool) :
    ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        wordMACCheckRel rowLen rel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols 2) encVOLECheckTail)))
      encBool := by
  let E := encProd encParamInput (encProd encBits (encProd (encWordCols 2) encVOLECheckTail))
  have hid := ComputableInPolyTime.id' (encIn := E)
  have hparam := hid.fst'
  have hrest := hid.snd'
  have hcols := hrest.snd'.fst'
  have htail := hrest.snd'.snd'
  have hwLen := hrowLen.comp hparam.fst'
  have hdec := macPreMsgDecoder.computableInPolyTime.comp htail.snd'.fst'
  have hp0 := hdec.fst'.fst'
  have hp1 := hdec.fst'.snd'
  have hw := computableInPolyTime_normWordBits hwLen hdec.snd'
  have hx := computableInPolyTime_xorBits hwLen htail.fst' hw
  have hr := hrel.comp (hparam.prod (hrest.fst'.prod hw))
  have hc0 : ComputableInPolyTime
      (fun a : (ℕ × List Bool) × List Bool × (Fin 2 → List Bool) ×
          List Bool × List Bool × List Bool =>
        normWordBits (rowLen a.1.1) (a.2.2.1 0)) E encBits :=
    computableInPolyTime_normWordBits hwLen
      ((ComputableInPolyTime.pi_apply (Index := Fin 2) encBits 0).comp hcols)
  have hc1 : ComputableInPolyTime
      (fun a : (ℕ × List Bool) × List Bool × (Fin 2 → List Bool) ×
          List Bool × List Bool × List Bool =>
        normWordBits (rowLen a.1.1) (a.2.2.1 1)) E encBits :=
    computableInPolyTime_normWordBits hwLen
      ((ComputableInPolyTime.pi_apply (Index := Fin 2) encBits 1).comp hcols)
  have hchal := htail.snd'.snd'
  have hb0 := ComputableInPolyTime.bitsGetDWithInput hchal (ComputableInPolyTime.const 0) false
  have hb1 := ComputableInPolyTime.bitsGetDWithInput hchal (ComputableInPolyTime.const 1) false
  have he0 := ComputableInPolyTime.ite' hb0
    (computableInPolyTime_xorBits hwLen hp0 hx) (computableInPolyTime_normWordBits hwLen hp0)
  have he1 := ComputableInPolyTime.ite' hb1
    (computableInPolyTime_xorBits hwLen hp1 hx) (computableInPolyTime_normWordBits hwLen hp1)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      (hr.prod (ComputableInPolyTime.decide_eq' hc0 he0))).prod
      (ComputableInPolyTime.decide_eq' hc1 he1))

/-- `wordMACCheckRel` under token encodings (`encPi encBits`) is computable in polynomial time
whenever `rowLen` and `rel` are. -/
theorem computableInPolyTime_wordMACCheckRelToken (rowLen : ℕ → ℕ)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (rel : ℕ → List Bool → List Bool → List Bool → Bool)
    (hrel : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool => rel p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd encParamInput (encProd encBits encBits)) encBool) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × (Fin 2 → List Bool) ×
          List Bool × List Bool × List Bool =>
        match p with
        | (n, ck, stmt, cols, uVec, preMsg, chal) =>
          wordMACCheckRel rowLen rel n ck stmt cols uVec preMsg chal)
      (encProd encUnary (encProd encBits (encProd encBits
        (encProd (encPi encBits) encVOLECheckTail))))
      encBool := by
  let E := encProd encUnary (encProd encBits (encProd encBits
    (encProd (encWordCols 2) encVOLECheckTail)))
  have hid := ComputableInPolyTime.id' (encIn := E)
  have hreassoc : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × (Fin 2 → List Bool) ×
          List Bool × List Bool × List Bool =>
        ((p.1, p.2.1), p.2.2.1, p.2.2.2.1, p.2.2.2.2))
      E (encProd encParamInput (encProd encBits (encProd (encWordCols 2) encVOLECheckTail))) :=
    (hid.fst'.prod hid.snd'.fst').prod hid.snd'.snd'
  exact (computableInPolyTime_wordMACCheckRelCons rowLen hrowLen rel hrel).comp hreassoc

private theorem bool_add_false_mul (a b : Bool) : a + false * b = a := by
  cases a <;> cases b <;> rfl

private theorem bool_add_true_mul (a b : Bool) : a + true * b = a + b := by
  cases a <;> cases b <;> rfl

private theorem verifierRows_col_eq {rowLen : ℕ} (n : ℕ)
    (rows : Fin (2 ^ 2) → BitString rowLen) (delta : BitString 2) (i : Fin 2) :
    (FAEST.convertExpandedRows 2
      (FAEST.verifierRows rows
        (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta))).columns i =
      if delta i then (FAEST.convertExpandedRows 2 rows).columns i +
        (FAEST.convertExpandedRows 2 rows).u
      else (FAEST.convertExpandedRows 2 rows).columns i := by
  rw [FAEST.convertExpandedRows_correlation, equivFin_symm_macChalToIdx]
  cases delta i <;> ext k <;> simp [bool_add_false_mul, bool_add_true_mul]

/-- Single-repetition VOLE-in-the-head soundness error `1 / 4` (`2⁻²`) for `wordMACCheckRel`
against any check relation `rel` agreeing with `Rel` on encoded `BitString` witnesses. -/
theorem wordMACCheckRel_sound_error {Stmt Wit : Type} {encStmt : Stmt ↪ List Bool}
    (rowLen : ℕ → ℕ) (decWitBit : ∀ n, BitString (rowLen n) → Wit)
    (Rel : ℕ → List Bool → Stmt → Wit → Bool)
    (rel : ℕ → List Bool → List Bool → List Bool → Bool)
    (hrel : ∀ n ck stmt (u : BitString (rowLen n)),
      rel n ck (encStmt stmt) (encBitString (rowLen n) u) = Rel n ck stmt (decWitBit n u))
    (n : ℕ) (ck : List Bool) :
    VOLEITHSoundnessError (decWitBit n) (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n)
      (Rel n ck)
      (wordVOLECheckRelBit 2 rowLen (fun _ => 2) encStmt (wordMACCheckRel rowLen rel) n ck)
      ((1 : ℝ≥0) / 4) := by
  intro stmt rows dCorr preMsg hFalse
  let u := (FAEST.convertExpandedRows 2 rows).u
  let v := (FAEST.convertExpandedRows 2 rows).columns
  let p0 := BitString.ofList (rowLen n) (macPreMsgDecoder.decode preMsg).1.1
  let p1 := BitString.ofList (rowLen n) (macPreMsgDecoder.decode preMsg).1.2
  let w := BitString.ofList (rowLen n) (macPreMsgDecoder.decode preMsg).2
  have hp0 :
      normWordBits (rowLen n) (macPreMsgDecoder.decode preMsg).1.1 = encBitString (rowLen n) p0 :=
    normWordBits_eq_encBitString _ _
  have hp1 :
      normWordBits (rowLen n) (macPreMsgDecoder.decode preMsg).1.2 = encBitString (rowLen n) p1 :=
    normWordBits_eq_encBitString _ _
  have hw :
      normWordBits (rowLen n) (macPreMsgDecoder.decode preMsg).2 = encBitString (rowLen n) w :=
    normWordBits_eq_encBitString _ _
  have heval : ∀ (delta : BitString 2),
      wordVOLECheckRelBit 2 rowLen (fun _ => 2) encStmt (wordMACCheckRel rowLen rel) n ck stmt
          (FAEST.convertExpandedRows 2
            (FAEST.verifierRows rows
              (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta))).columns
          dCorr preMsg delta = true →
      Rel n ck stmt (decWitBit n w) = true ∧
        (if delta 0 then v 0 + u else v 0) = (if delta 0 then p0 + (dCorr + w) else p0) ∧
        (if delta 1 then v 1 + u else v 1) = (if delta 1 then p1 + (dCorr + w) else p1) := by
    intro delta hchk
    dsimp only [wordVOLECheckRelBit, wordMACCheckRel] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hr, h0⟩, h1⟩
    rw [hw, hrel] at hr
    have hd0 : (encBitString 2 delta).getD 0 false = delta 0 := rfl
    have hd1 : (encBitString 2 delta).getD 1 false = delta 1 := rfl
    rw [normWordBits_encBitString, verifierRows_col_eq, hd0, hw] at h0
    rw [normWordBits_encBitString, verifierRows_col_eq, hd1, hw] at h1
    have h0' :
        (if delta 0 then v 0 + u else v 0) = if delta 0 then p0 + (dCorr + w) else p0 := by
      apply (encBitString (rowLen n)).injective
      cases hdb : delta 0 <;> simp only [hdb, ↓reduceIte] at h0 ⊢
      · rwa [hp0] at h0
      · rwa [xorBits_encBitString, xorBits_left_encBitString] at h0
    have h1' :
        (if delta 1 then v 1 + u else v 1) = if delta 1 then p1 + (dCorr + w) else p1 := by
      apply (encBitString (rowLen n)).injective
      cases hdb : delta 1 <;> simp only [hdb, ↓reduceIte] at h1 ⊢
      · rwa [hp1] at h1
      · rwa [xorBits_encBitString, xorBits_left_encBitString] at h1
    exact ⟨hr, h0', h1'⟩
  let S_acc : Set (BitString 2) := {delta : BitString 2 |
    wordVOLECheckRelBit 2 rowLen (fun _ => 2) encStmt (wordMACCheckRel rowLen rel) n ck stmt
      (FAEST.convertExpandedRows 2
        (FAEST.verifierRows rows (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta))).columns
      dCorr preMsg delta = true}
  have hsub : S_acc.Subsingleton := by
    intro d₁ hd₁ d₂ hd₂
    rcases heval d₁ hd₁ with ⟨hr1, hd10, hd11⟩
    rcases heval d₂ hd₂ with ⟨_, hd20, hd21⟩
    have hwne : dCorr + u ≠ w := fun heq => by rw [← heq, hFalse] at hr1; cases hr1
    have hneq0 : u ≠ dCorr + w := fun heq => hwne (by
      funext k
      have hk := congrFun heq k
      simp only [Pi.add_apply, Bool.add_eq_xor] at hk ⊢
      rw [hk, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor])
    ext j
    rcases j with ⟨_ | _ | j, hj⟩
    · rw [show (⟨0, hj⟩ : Fin 2) = 0 from Fin.ext rfl]
      cases h1b : d₁ 0 <;> cases h2b : d₂ 0
      · rfl
      · simp only [h1b, h2b, Bool.false_eq_true, ↓reduceIte] at hd10 hd20
        rw [← hd10] at hd20
        exact False.elim (hneq0 (add_left_cancel hd20))
      · simp only [h1b, h2b, Bool.false_eq_true, ↓reduceIte] at hd10 hd20
        rw [← hd20] at hd10
        exact False.elim (hneq0 (add_left_cancel hd10))
      · rfl
    · rw [show (⟨1, hj⟩ : Fin 2) = 1 from Fin.ext rfl]
      cases h1b : d₁ 1 <;> cases h2b : d₂ 1
      · rfl
      · simp only [h1b, h2b, Bool.false_eq_true, ↓reduceIte] at hd11 hd21
        rw [← hd11] at hd21
        exact False.elim (hneq0 (add_left_cancel hd21))
      · simp only [h1b, h2b, Bool.false_eq_true, ↓reduceIte] at hd11 hd21
        rw [← hd21] at hd11
        exact False.elim (hneq0 (add_left_cancel hd11))
      · rfl
    · omega
  by_cases hne : ∃ δ, δ ∈ S_acc
  · rcases hne with ⟨δ, hδ⟩
    change (PMF.uniformOfFintype (BitString 2)).toOuterMeasure S_acc ≤
      (((1 : ℝ≥0) / 4 : ℝ≥0) : ℝ≥0∞)
    rw [hsub.eq_singleton_of_mem hδ, PMF.toOuterMeasure_apply_singleton]
    simp only [PMF.uniformOfFintype_apply, BitString, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    norm_num
  · have hemp : S_acc = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => hne ⟨x, hx⟩
    change (PMF.uniformOfFintype (BitString 2)).toOuterMeasure S_acc ≤
      (((1 : ℝ≥0) / 4 : ℝ≥0) : ℝ≥0∞)
    rw [hemp]
    simp

/-- Honest completeness of `wordMACCheckRel`: on valid VOLE-committed witnesses satisfying `Rel`,
all four two-bit challenges pass verification. -/
theorem wordMACCheckRel_complete {Stmt Wit : Type} {encStmt : Stmt ↪ List Bool}
    (rowLen : ℕ → ℕ) (decWitBit : ∀ n, BitString (rowLen n) → Wit)
    (Rel : ℕ → List Bool → Stmt → Wit → Bool)
    (rel : ℕ → List Bool → List Bool → List Bool → Bool)
    (hrel : ∀ n ck stmt (u : BitString (rowLen n)),
      rel n ck (encStmt stmt) (encBitString (rowLen n) u) = Rel n ck stmt (decWitBit n u))
    (n : ℕ) (ck : List Bool) (stmt : Stmt) (rows : Fin (2 ^ 2) → BitString (rowLen n))
    (dCorr : BitString (rowLen n))
    (hTrue : Rel n ck stmt (decWitBit n (dCorr + (FAEST.convertExpandedRows 2 rows).u)) = true) :
    let v := (FAEST.convertExpandedRows 2 rows).columns
    let w := dCorr + (FAEST.convertExpandedRows 2 rows).u
    let preMsg := encProd (encProd encBits encBits) encBits
      ((encBitString (rowLen n) (v 0), encBitString (rowLen n) (v 1)),
        encBitString (rowLen n) w)
    ∀ delta : BitString 2,
      wordVOLECheckRelBit 2 rowLen (fun _ => 2) encStmt (wordMACCheckRel rowLen rel) n ck stmt
        (FAEST.convertExpandedRows 2
          (FAEST.verifierRows rows (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta))).columns
        dCorr preMsg delta = true := by
  intro v w preMsg delta
  simp only [wordVOLECheckRelBit, wordMACCheckRel, preMsg, macPreMsgDecoder.decode_enc]
  rw [normWordBits_encBitString, hrel, hTrue, Bool.true_and, xorBits_encBitString]
  have hsum : dCorr + w = (FAEST.convertExpandedRows 2 rows).u := by
    ext k
    simp only [w, Pi.add_apply, Bool.add_eq_xor]
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  rw [hsum]
  have hd0 : (encBitString 2 delta).getD 0 false = delta 0 := rfl
  have hd1 : (encBitString 2 delta).getD 1 false = delta 1 := rfl
  rw [verifierRows_col_eq, verifierRows_col_eq, hd0, hd1]
  dsimp only [v]
  cases delta 0 <;> cases delta 1 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, normWordBits_encBitString,
      xorBits_encBitString, decide_true, Bool.and_self]

end CslibFrontierTests.Crypto.AnonymousTokenTestSupport
