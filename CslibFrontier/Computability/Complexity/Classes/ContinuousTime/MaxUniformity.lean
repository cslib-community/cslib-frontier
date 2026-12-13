/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.VectorField
import CslibFrontier.Computability.Circuit.Boolean.Unbounded
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
import CslibFrontier.Computability.Circuit.Boolean.UniformAC0DNF
import CslibFrontier.Computability.Circuit.Boolean.UniformTC
import CslibFrontier.Computability.Circuit.CastLE
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Encoding.LogSpace
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.WireNumber
import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Circuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Tactic.LogSpace
import CslibFrontier.Tactic.Space

/-!
# Uniform Boolean circuit constructions for the `MAX` continuous-time flow

Discharges all five `nc1Discipline` circuit-compilation obligations for both bounded-entry `MAX`
(`BoundedMaxInstance B`) and arbitrary-bit-width `MAX` (`MaxInstance`, via gap-preserving parameter
rescaling into `[2, 3]`):

* `maxField_uniform`: `LogspaceUniformAC 0 ⊆ LogspaceUniformNC 1` generation of `maxVectorField`
  via `mem_LogspaceUniformAC_zero_unaryQuery` and logspace unary-pair tokenization.
* `maxDecode_uniform`: `LogspaceUniformAC 0 ⊆ LogspaceUniformNC 1` decoding of `List.findIdx id`
  via `mem_LogspaceUniformAC_zero_of_dnf_range`.
* `maxShape_uniform`, `boundedMaxShape_uniform`, `maxRescaledParams_uniform`,
  `boundedMaxParams_uniform`: `LogspaceUniformTC 0 ⊆ LogspaceUniformNC 1` uniform extraction of
  shape and parameters from `encIntList`, compiled via a shared layered `TC⁰` builder
  (`LayeredTCSpec`) and `Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots`.
* `maxInit_uniform`, `boundedMaxInit_uniform`: `LogspaceUniformNCAll` initialization of the
  simplex barycenter `(1/m, ..., 1/m)` via `LogspaceUniformTC 0 ⊆ L ⊆ NL ⊆ LogspaceUniformNC 2`.

## References

* [A. Ben-Hur, H. T. Siegelmann, S. Fishman,
  *A Theory of Complexity for Continuous Time Systems*][BenHurSiegelmannFishman2002]
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Part 1: `MAX` instances, encodings, and target problems -/

/-- An instance of the integer maximum-finding problem (`MAX`): a list of at least two positive
integers with a unique maximum entry at `maxIdx`. -/
structure MaxInstance where
  /-- The input list of positive integers `c₀, ..., c_{m-1}`. -/
  entries : List ℤ
  /-- At least two entries (ensuring a non-degenerate simplex comparison). -/
  two_le_length : 2 ≤ entries.length
  /-- Every entry is strictly positive (ensuring negative radial Jacobian eigenvalue `-c_k < 0`). -/
  pos : ∀ i : Fin entries.length, 0 < entries[i]
  /-- Index of the unique maximum entry. -/
  maxIdx : Fin entries.length
  /-- Strict maximality of `entries[maxIdx]`. -/
  strict_max : ∀ j : Fin entries.length, j ≠ maxIdx → entries[j] < entries[maxIdx]

/-- Two `MaxInstance`s with equal entry lists are equal (the unique maximum index is determined). -/
theorem MaxInstance.ext_entries {a b : MaxInstance} (h : a.entries = b.entries) : a = b := by
  cases a with
  | mk ea h2a hpa ia hsa =>
    cases b with
    | mk eb h2b hpb ib hsb =>
      dsimp only at h
      subst h
      have hi : ia = ib := by
        by_contra hne
        have h1 := hsa ib (Ne.symm hne)
        have h2 := hsb ia hne
        omega
      subst hi
      rfl

/-- Binary encoding of arbitrary-bit-width `MaxInstance` via `encIntList`. -/
@[expose] def encMaxInstance : MaxInstance ↪ List Bool where
  toFun a := encIntList a.entries
  inj' _ _ h := MaxInstance.ext_entries (encIntList.injective h)

/-- The target function of general arbitrary-bit-width `MAX`: return `a.maxIdx.val`. -/
@[expose] def maxIndexFun (a : MaxInstance) : ℕ :=
  a.maxIdx.val

/-- Decision version of `MAX`: whether the unique maximum entry is at index `0`. -/
@[expose] def maxZeroLang : Set MaxInstance :=
  {a | a.maxIdx.val = 0}

/-- Bounded-entry `MAX` instance whose positive integer entries are bounded above by `B`.
For any fixed `B ≥ 2`, this retains arbitrary list lengths `m ≥ 2` and all unit-gap `[1, ..., 1, 2]`
instances exhibiting `Θ(log m)` halting time while satisfying `ContinuousTimeSystem`'s uniform
parameter, speed, and spectral bounds. -/
structure BoundedMaxInstance (B : ℕ) extends MaxInstance where
  /-- Uniform upper bound `entries[i] ≤ B` on all entries. -/
  le_bound : ∀ i : Fin entries.length, entries[i] ≤ B

/-- Two `BoundedMaxInstance B` values with equal entry lists are equal. -/
theorem BoundedMaxInstance.ext_entries {B : ℕ} {a b : BoundedMaxInstance B}
    (h : a.entries = b.entries) : a = b := by
  cases a with
  | mk ma ha =>
    cases b with
    | mk mb hb =>
      have h' : ma = mb := MaxInstance.ext_entries h
      subst h'
      rfl

/-- Binary encoding of `BoundedMaxInstance B` using the integer-list encoding `encIntList`. -/
@[expose] def encBoundedMaxInstance (B : ℕ) : BoundedMaxInstance B ↪ List Bool where
  toFun a := encIntList a.entries
  inj' _ _ h := BoundedMaxInstance.ext_entries (encIntList.injective h)

/-- The target function of bounded-entry `MAX`: return the index `a.maxIdx.val` of the unique
maximum entry. -/
@[expose] def boundedMaxIndexFun (B : ℕ) (a : BoundedMaxInstance B) : ℕ :=
  a.maxIdx.val

/-- Decision version of bounded-entry `MAX`: whether the unique maximum is at index `0`. -/
@[expose] def boundedMaxZeroLang (B : ℕ) : Set (BoundedMaxInstance B) :=
  {a | a.maxIdx.val = 0}

/-- Rational parameters extracted directly from a `MaxInstance`. -/
@[expose] def maxParams (a : MaxInstance) : Fin a.entries.length → ℚ :=
  fun i => (a.entries[i] : ℚ)

/-- Gap-preserving rescaled rational parameters into `{2, 3}` for arbitrary-bit-width `MAX`:
`3` at `a.maxIdx` and `2` at all other coordinates, maintaining parameter bound `≤ 3`, unit gap
`3 - 2 = 1`, and Hurwitz stability regardless of input integer bit width. -/
@[expose] def rescaledMaxParams (a : MaxInstance) : Fin a.entries.length → ℚ :=
  fun i => if i = a.maxIdx then 3 else 2

/-- The open standard `(m - 1)`-simplex `{x ∈ ℝ^m | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}`. -/
@[expose] def openSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}

/-- The simplex replicator vector field for `MAX` ([BenHurSiegelmannFishman2002]):
for `m ≥ 2`, `F_i(x; c) = x_i * (c_i - ∑_j c_j * x_j)`; for `m = 1`, `1 - x₀`. -/
@[expose] def maxVectorField (m : ℕ) : VectorFieldFormula m m :=
  if m = 1 then
    fun i => VectorFieldExpr.sub (.const 1) (.var i)
  else
    fun i => .mul (.var i) (.sub (.param i) (.sum m fun j => .mul (.param j) (.var j)))

/-! ### Part 2: `LogspaceUniformAC 0` wrappers, `maxField_uniform`, and `maxDecode_uniform` -/

/-- Any logspace-computable function `f : ℕ → β` on unary inputs is `BitComputableIn` for
`LogspaceUniformAC 0` via `mem_LogspaceUniformAC_zero_unaryQuery`. -/
theorem bitComputableIn_AC0_of_logSpace_unary {β : Type} {encOut : β ↪ List Bool}
    (f : ℕ → β) (hf : ComputableInLogSpace f encUnary encOut) :
    BitComputableIn (LogspaceUniformAC 0) encUnary encOut f := by
  obtain ⟨c, d, hlen⟩ := hf.polyBounded_length.exists_le
  refine ⟨⟨fun n => c * (n + 1) ^ d, PolynomiallyBounded.of_forall_le c d fun _ => le_rfl,
      fun m => ?_⟩, ?_, ?_⟩
  · simpa only [encUnary_apply, List.length_replicate] using hlen m
  · let P (j m : ℕ) : Bool := ((encOut (f m)).drop j).headD false
    have hP : ComputableInLogSpace (fun p : ℕ × ℕ => P p.1 p.2)
        (encProd encUnary encUnary) encBool :=
      ComputableInLogSpace.bitsHeadD false |>.comp'
        (ComputableInLogSpace.bitsDrop'
          (hf.encoding_comp.comp' (ComputableInLogSpace.snd encUnary encUnary))
          (ComputableInLogSpace.fst encUnary encUnary))
    have hlang : outputBitLanguage encUnary encOut f =
        {w | ∃ j m : ℕ, w = encProd encUnary encUnary (j, m) ∧ P j m = true} := by
      ext w
      simp only [outputBitLanguage, encBitQuery, P]
      refine ⟨fun ⟨m, j, hw, hj⟩ => ⟨j, m, hw, ?_⟩,
        fun ⟨j, m, hw, hj⟩ => ⟨m, j, hw, ?_⟩⟩
      · simp [List.head?_drop, hj]
      · rw [List.headD_eq_head?, List.head?_drop] at hj
        cases hget : (encOut (f m))[j]? with
        | none => simp [hget] at hj
        | some b =>
          cases b
          · simp [hget] at hj
          · simp
    rw [hlang]
    exact mem_LogspaceUniformAC_zero_unaryQuery P hP
  · let Q (j m : ℕ) : Bool := decide (j < (encOut (f m)).length)
    have hQ : ComputableInLogSpace (fun p : ℕ × ℕ => Q p.1 p.2)
        (encProd encUnary encUnary) encBool :=
      ComputableInLogSpace.unaryLt (ComputableInLogSpace.fst encUnary encUnary)
        (ComputableInLogSpace.bitsLength.comp'
          (hf.encoding_comp.comp' (ComputableInLogSpace.snd encUnary encUnary)))
    have hlang : outputLenLanguage encUnary encOut f =
        {w | ∃ j m : ℕ, w = encProd encUnary encUnary (j, m) ∧ Q j m = true} := by
      ext w
      simp only [outputLenLanguage, encBitQuery, Q, decide_eq_true_eq]
      exact ⟨fun ⟨m, j, hw, hj⟩ => ⟨j, m, hw, hj⟩,
        fun ⟨j, m, hw, hj⟩ => ⟨m, j, hw, hj⟩⟩
    rw [hlang]
    exact mem_LogspaceUniformAC_zero_unaryQuery Q hQ

private noncomputable def maxFieldTokPrefix (n i : ℕ) : List ExprToken :=
  [.mul, .var i, .add, .param i, .neg, .sum n]

private def maxFieldTokPair (j : ℕ) : List ExprToken :=
  [.mul, .param j, .var j]

private theorem maxVectorField_tokens_of_two_le {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (maxVectorField n i).tokens =
      maxFieldTokPrefix n i.val ++
        ((List.range n).map maxFieldTokPair).flatten := by
  have hne : n ≠ 1 := by omega
  simp only [maxVectorField, hne, ↓reduceIte, VectorFieldExpr.sub, VectorFieldExpr.tokens,
    maxFieldTokPrefix, List.cons_append, List.nil_append]
  congr 6
  rw [List.flatten_eq_flatMap, List.flatMap_map, ← List.map_coe_finRange_eq_range,
    List.flatMap_map]
  rfl

private theorem computableInLogSpace_exprToken_var :
    ComputableInLogSpace ExprToken.var encUnary encExprToken :=
  (ComputableInLogSpace.const (encIn := encUnary) (encMid := encBits)
    [false, false, false]).bitsAppend
    (ComputableInLogSpace.unaryToBinary (ComputableInLogSpace.id (encIn := encUnary))).encoding_comp
    |>.congr fun _ => rfl

private theorem computableInLogSpace_exprToken_param :
    ComputableInLogSpace ExprToken.param encUnary encExprToken :=
  (ComputableInLogSpace.const (encIn := encUnary) (encMid := encBits)
    [false, false, true]).bitsAppend
    (ComputableInLogSpace.unaryToBinary (ComputableInLogSpace.id (encIn := encUnary))).encoding_comp
    |>.congr fun _ => rfl

private theorem computableInLogSpace_exprToken_sum :
    ComputableInLogSpace ExprToken.sum encUnary encExprToken :=
  (ComputableInLogSpace.const (encIn := encUnary) (encMid := encBits)
    [true, true, false]).bitsAppend
    (ComputableInLogSpace.unaryToBinary (ComputableInLogSpace.id (encIn := encUnary))).encoding_comp
    |>.congr fun _ => rfl

private theorem computableInLogSpace_maxFieldExprTokens :
    ComputableInLogSpace
      (fun p : ℕ × ℕ =>
        maxFieldTokPrefix p.1 p.2 ++ ((List.range p.1).map maxFieldTokPair).flatten)
      (encProd encUnary encUnary) (encList encExprToken) := by
  have hvar1 := computableInLogSpace_exprToken_var.comp'
    (ComputableInLogSpace.snd encUnary encUnary)
  have hpar1 := computableInLogSpace_exprToken_param.comp'
    (ComputableInLogSpace.snd encUnary encUnary)
  have hsum := computableInLogSpace_exprToken_sum.comp'
    (ComputableInLogSpace.fst encUnary encUnary)
  have hpref : ComputableInLogSpace (fun p : ℕ × ℕ => maxFieldTokPrefix p.1 p.2)
      (encProd encUnary encUnary) (encList encExprToken) := by
    unfold maxFieldTokPrefix
    exact ComputableInLogSpace.listCons (ComputableInLogSpace.const ExprToken.mul)
      (ComputableInLogSpace.listCons hvar1
        (ComputableInLogSpace.listCons (ComputableInLogSpace.const ExprToken.add)
          (ComputableInLogSpace.listCons hpar1
            (ComputableInLogSpace.listCons (ComputableInLogSpace.const ExprToken.neg)
              (ComputableInLogSpace.listCons hsum (ComputableInLogSpace.const []))))))
  have hpair : ComputableInLogSpace (fun q : (ℕ × ℕ) × ℕ => maxFieldTokPair q.2)
      (encProd (encProd encUnary encUnary) encUnary) (encList encExprToken) := by
    unfold maxFieldTokPair
    have hs := ComputableInLogSpace.snd (encProd encUnary encUnary) encUnary
    exact ComputableInLogSpace.listCons (ComputableInLogSpace.const ExprToken.mul)
      (ComputableInLogSpace.listCons (computableInLogSpace_exprToken_param.comp' hs)
        (ComputableInLogSpace.listCons (computableInLogSpace_exprToken_var.comp' hs)
          (ComputableInLogSpace.const [])))
  have hbody := (ComputableInLogSpace.listFlatten encExprToken).comp'
    (ComputableInLogSpace.map_range (.pair .unary .unary)
      (ComputableInLogSpace.fst encUnary encUnary) hpair)
  exact ComputableInLogSpace.listAppend hpref hbody

private noncomputable def maxFieldTokCode (m : ℕ) : List Bool :=
  delimit (encUnary m) ++ delimit (encUnary m) ++
    encList (encList encExprToken)
      ((List.range m).map fun i =>
        maxFieldTokPrefix m i ++ ((List.range m).map maxFieldTokPair).flatten)

private theorem encList_encExpr_eq (d p : ℕ) (l : List (VectorFieldExpr d p)) :
    encList (encExpr d p) l = encList (encList encExprToken) (l.map VectorFieldExpr.tokens) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [encList_cons, List.map_cons, encList_cons, ih]
    rfl

/-- Uniform `NC¹` generation of `maxVectorField (max m 1)` (`LogspaceUniformAC 0 ⊆
LogspaceUniformNC 1`). -/
theorem maxField_uniform :
    BitComputableIn nc1Discipline.fieldClass encUnary encFieldSpec
      (fun m => ⟨max m 1, max m 1, maxVectorField (max m 1)⟩) := by
  refine (bitComputableIn_AC0_of_logSpace_unary _ ?_).of_ac0_to_nc1
  have hge2 : ComputableInLogSpace maxFieldTokCode encUnary encBits := by
    have hf : ComputableInLogSpace
        (fun m : ℕ => (List.range m).map fun i =>
          maxFieldTokPrefix m i ++ ((List.range m).map maxFieldTokPair).flatten)
        encUnary (encList (encList encExprToken)) :=
      ComputableInLogSpace.map_range .unary (ComputableInLogSpace.id (encIn := encUnary))
        computableInLogSpace_maxFieldExprTokens
    have hpre := ComputableInLogSpace.delimit.comp (ComputableInLogSpace.id (encIn := encUnary))
    exact (ComputableInLogSpace.bitsAppend (ComputableInLogSpace.bitsAppend hpre hpre)
      hf.encoding_comp).congr fun _ => rfl
  have hite : ComputableInLogSpace
      (fun m : ℕ => if decide (m ≤ 1) then
        encFieldSpec ⟨1, 1, maxVectorField 1⟩
      else maxFieldTokCode m)
      encUnary encBits :=
    ComputableInLogSpace.ite (ComputableInLogSpace.unaryLeConst 1
      (ComputableInLogSpace.id (encIn := encUnary)))
      (ComputableInLogSpace.const _) hge2
  refine hite.congr fun m => ?_
  by_cases hm : m ≤ 1
  · rw [ite_eq_left (decide_eq_true hm)]
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> rfl
  · have hmax : max m 1 = m := max_eq_left (by omega)
    have hspec : encFieldSpec ⟨max m 1, max m 1, maxVectorField (max m 1)⟩ =
        encFieldSpec ⟨m, m, maxVectorField m⟩ :=
      congrArg (fun d => encFieldSpec ⟨d, d, maxVectorField d⟩) hmax
    rw [ite_eq_right (by simp [hm]), hspec]
    simp only [encFieldSpec, encSigma_apply, encVectorFieldFormula, encList_encExpr_eq,
      maxFieldTokCode, encBits_apply, Function.Embedding.coeFn_mk]
    rw [List.append_assoc]
    refine congrArg (fun xs => delimit (encUnary m) ++ (delimit (encUnary m) ++
        encList (encList encExprToken) xs)) ?_
    refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
    have hi : i < m := by simpa using hi₁
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range]
    exact maxVectorField_tokens_of_two_le (by omega) ⟨i, hi⟩

private theorem findIdx_id_eq_iff (bs : List Bool) (k : ℕ) :
    bs.findIdx id = k ↔
      k ≤ bs.length ∧ (∀ j (hj : j < bs.length), j < k → bs[j] = false) ∧
        (∀ hk : k < bs.length, bs[k] = true) := by
  induction bs generalizing k with
  | nil => cases k <;> simp
  | cons b bs ih =>
    cases b with
    | true =>
      cases k with
      | zero => simp [List.findIdx_cons]
      | succ k =>
        simp only [List.findIdx_cons, id_eq, ↓reduceIte, List.length_cons]
        refine ⟨fun h => absurd h (Nat.succ_ne_zero _).symm, fun ⟨_, h0, _⟩ => ?_⟩
        exact Bool.noConfusion (h0 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ k))
    | false =>
      cases k with
      | zero =>
        simp only [List.findIdx_cons, id_eq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        refine ⟨fun h => absurd h (Nat.succ_ne_zero _), fun ⟨_, _, hk⟩ => ?_⟩
        exact Bool.noConfusion (hk (Nat.zero_lt_succ bs.length))
      | succ k =>
        simp only [List.findIdx_cons, id_eq, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          Nat.add_right_cancel_iff]
        rw [ih k]
        refine ⟨fun ⟨hle, h0, hk⟩ =>
            ⟨Nat.succ_le_succ hle, fun j hj hjk => ?_, fun hk' => ?_⟩,
          fun ⟨hle, h0, hk⟩ =>
            ⟨Nat.le_of_succ_le_succ hle, fun j hj hjk => ?_, fun hk' => ?_⟩⟩
        · cases j with
          | zero => rfl
          | succ j => exact h0 j (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hjk)
        · exact hk (Nat.lt_of_succ_lt_succ hk')
        · exact h0 (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hjk)
        · exact hk (Nat.succ_lt_succ hk')

private theorem findIdx_le_length (bs : List Bool) : bs.findIdx id ≤ bs.length :=
  ((findIdx_id_eq_iff bs (bs.findIdx id)).mp rfl).1

private theorem bits_getD_eq_testBit (n j : ℕ) : n.bits.getD j false = n.testBit j := by
  induction n using Nat.binaryRec' generalizing j with
  | zero => simp
  | bit b m h ih =>
    rw [Nat.bits_append_bit m b h]
    cases j with
    | zero =>
      rw [List.getD_cons_zero, Nat.testBit_zero, Nat.bit_val]
      cases b <;> simp [Nat.add_mod]
    | succ j =>
      rw [List.getD_cons_succ, Nat.testBit_succ, Nat.bit_div_two, ih]

private theorem getElem?_bits_eq_some_true_iff (n j : ℕ) :
    n.bits[j]? = some true ↔ n.testBit j = true := by
  rw [← bits_getD_eq_testBit, List.getD_eq_getElem?_getD]
  cases n.bits[j]? with
  | none => simp
  | some b => cases b <;> simp

private def decodeClauseLen (N idx : ℕ) : ℕ :=
  min (2 * (idx / (N + 1)) + 1 + idx % (N + 1) + 1) N

private def decodeClauseLitWire (N idx r : ℕ) : ℕ :=
  let j := idx / (N + 1)
  let k := idx % (N + 1)
  if decide (r < 2 * j) then r
  else if decide (r = 2 * j) then N + r
  else if decide (r < 2 * j + 1 + k) then N + r
  else r

private theorem computableInLogSpace_decodeClauseLen :
    ComputableInLogSpace (fun p : ℕ × ℕ => decodeClauseLen p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  unfold decodeClauseLen
  logspace

private theorem computableInLogSpace_decodeClauseLitWire :
    ComputableInLogSpace (fun q : (ℕ × ℕ) × ℕ => decodeClauseLitWire q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encUnary) encNat := by
  unfold decodeClauseLitWire
  exact ComputableInLogSpace.unaryToBinary (by logspace)

private theorem decode_dnf_clause_logspace (active : ℕ → ℕ → Bool)
    (hact : ComputableInLogSpace (fun p : ℕ × ℕ => active p.1 p.2)
      (encProd encUnary encUnary) encBool) :
    ComputableInLogSpace
      (fun p : ℕ × ℕ =>
        let j := p.2 / (p.1 + 1)
        let k := p.2 % (p.1 + 1)
        let len := min (2 * j + 1 + k + 1) p.1
        Unbounded.dnfClauseRow (active p.1 p.2)
          (List.ofFn fun r : Fin len =>
            (⟨r.val, lt_of_lt_of_le r.isLt (Nat.min_le_right _ _)⟩,
              if r.val < 2 * j then true else if r.val = 2 * j then false
              else if r.val < 2 * j + 1 + k then false else true)))
      (encProd encUnary encUnary) (Circuit.encGate Unbounded.encOp) := by
  have hop : ComputableInLogSpace
      (fun p : ℕ × ℕ => Unbounded.Op.and (decodeClauseLen p.1 p.2))
      (encProd encUnary encUnary) Unbounded.encOp :=
    (show ComputableInLogSpace (fun p : ℕ × ℕ => 2 * decodeClauseLen p.1 p.2 + 1)
        (encProd encUnary encUnary) encUnary by
      have h := computableInLogSpace_decodeClauseLen; logspace).congr fun _ => rfl
  have hwires := ComputableInLogSpace.map_range (.pair .unary .unary)
    computableInLogSpace_decodeClauseLen computableInLogSpace_decodeClauseLitWire
  refine (ComputableInLogSpace.ite hact (ComputableInLogSpace.pair hop hwires)
    (ComputableInLogSpace.const (Unbounded.Op.or 0, ([] : List ℕ)))).congr_fun fun p => ?_
  dsimp only
  cases active p.1 p.2 with
  | false => simp [Unbounded.dnfClauseRow]
  | true =>
    simp only [Unbounded.dnfClauseRow, ↓reduceIte, decodeClauseLen, List.length_ofFn,
      Prod.mk.injEq, true_and]
    refine List.ext_getElem (by simp) fun r _ _ => ?_
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range, decodeClauseLitWire]
    by_cases h1 : r < 2 * (p.2 / (p.1 + 1))
    · simp [h1]
    · by_cases h2 : r = 2 * (p.2 / (p.1 + 1))
      · simp [h2]
      · by_cases h3 : r < 2 * (p.2 / (p.1 + 1)) + 1 + p.2 % (p.1 + 1) <;> simp [h1, h2, h3]

/-- Soundness of the bounded-index DNF clause encoding for `bs.findIdx id`. -/
private theorem decode_dnf_mp (P : ℕ → ℕ → Bool) (N : ℕ) (x : BitString N)
    (h : ∃ idx < N * (N + 1),
      (P (idx / (N + 1)) (idx % (N + 1)) &&
        decide (2 * (idx / (N + 1)) < N) &&
        decide (idx % (N + 1) ≤ N - (2 * (idx / (N + 1)) + 1))) = true ∧
      ∀ p ∈ List.ofFn fun r : Fin (min (2 * (idx / (N + 1)) + 1 + idx % (N + 1) + 1) N) =>
          (⟨r.val, lt_of_lt_of_le r.isLt (Nat.min_le_right _ _)⟩,
            if r.val < 2 * (idx / (N + 1)) then true
            else if r.val = 2 * (idx / (N + 1)) then false
            else if r.val < 2 * (idx / (N + 1)) + 1 + idx % (N + 1) then false else true),
        x p.1 = p.2) :
    ∃ bs : List Bool, ∃ j : ℕ,
      List.ofFn x = encProd encUnary encBits (j, bs) ∧ P j (bs.findIdx id) = true := by
  rcases h with ⟨idx, _, hact, hall⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hact
  rcases hact with ⟨⟨hP, hjN⟩, hklen⟩
  let j := idx / (N + 1)
  let k := idx % (N + 1)
  let bs := (List.ofFn x).drop (2 * j + 1)
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff] at hall
  change ∀ r : Fin (min (2 * j + 1 + k + 1) N),
      x ⟨r.val, lt_of_lt_of_le r.isLt (Nat.min_le_right _ _)⟩ =
        (if r.val < 2 * j then true else if r.val = 2 * j then false
         else if r.val < 2 * j + 1 + k then false else true) at hall
  have hx_eq : List.ofFn x = encProd encUnary encBits (j, bs) := by
    refine (ofFn_eq_encProd_encUnary_encBits_iff x j bs).mpr
      ⟨hjN, fun r hr => ?_, ?_, rfl⟩
    · have h0 := hall ⟨r.val, lt_min (by omega) r.isLt⟩
      rw [ite_eq_left hr] at h0; exact h0
    · have h0 := hall ⟨2 * j, lt_min (by omega) hjN⟩
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl] at h0; exact h0
  have hfind : bs.findIdx id = k := by
    have hlen_bs : bs.length = N - (2 * j + 1) := by simp [bs]
    refine (findIdx_id_eq_iff bs k).mpr ⟨by omega, fun t htl ht => ?_, fun hkt => ?_⟩
    · have hlt : 2 * j + 1 + t < min (2 * j + 1 + k + 1) N := by omega
      have h0 := hall ⟨2 * j + 1 + t, hlt⟩
      dsimp only at h0
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at h0
      simpa [bs, List.getElem_drop, List.getElem_ofFn] using h0
    · have hlt : 2 * j + 1 + k < min (2 * j + 1 + k + 1) N := by omega
      have h0 := hall ⟨2 * j + 1 + k, hlt⟩
      dsimp only at h0
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h0
      simpa [bs, List.getElem_drop, List.getElem_ofFn] using h0
  exact ⟨bs, j, hx_eq, hfind ▸ hP⟩

/-- Completeness of the bounded-index DNF clause encoding for `bs.findIdx id`. -/
private theorem decode_dnf_mpr (P : ℕ → ℕ → Bool) (N : ℕ) (x : BitString N)
    (h : ∃ bs : List Bool, ∃ j : ℕ,
      List.ofFn x = encProd encUnary encBits (j, bs) ∧ P j (bs.findIdx id) = true) :
    ∃ idx < N * (N + 1),
      (P (idx / (N + 1)) (idx % (N + 1)) &&
        decide (2 * (idx / (N + 1)) < N) &&
        decide (idx % (N + 1) ≤ N - (2 * (idx / (N + 1)) + 1))) = true ∧
      ∀ p ∈ List.ofFn fun r : Fin (min (2 * (idx / (N + 1)) + 1 + idx % (N + 1) + 1) N) =>
          (⟨r.val, lt_of_lt_of_le r.isLt (Nat.min_le_right _ _)⟩,
            if r.val < 2 * (idx / (N + 1)) then true
            else if r.val = 2 * (idx / (N + 1)) then false
            else if r.val < 2 * (idx / (N + 1)) + 1 + idx % (N + 1) then false else true),
        x p.1 = p.2 := by
  rcases h with ⟨bs, j, hxeq, hP⟩
  obtain ⟨hjN, hones, hzero, hdrop⟩ :=
    (ofFn_eq_encProd_encUnary_encBits_iff x j bs).mp hxeq
  let k := bs.findIdx id
  have hklen : k ≤ bs.length := findIdx_le_length bs
  have hN : bs.length = N - (2 * j + 1) := by
    simpa using congrArg List.length hdrop
  have hfind := (findIdx_id_eq_iff bs k).mp rfl
  let idx := j * (N + 1) + k
  have hk_le : k ≤ N - (2 * j + 1) := by rw [← hN]; exact hklen
  have hidx_eq : idx = k + (N + 1) * j := by
    dsimp only [idx]; rw [Nat.add_comm, Nat.mul_comm j (N + 1)]
  have hj_eq : idx / (N + 1) = j := by
    rw [hidx_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hk_eq : idx % (N + 1) = k := by
    rw [hidx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hidx_lt : idx < N * (N + 1) := by
    have : (j + 1) * (N + 1) ≤ N * (N + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  refine ⟨idx, hidx_lt, ?_, ?_⟩
  · simp only [hj_eq, hk_eq, hjN, hk_le, decide_true, Bool.and_true]
    exact hP
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, hj_eq, hk_eq]
  intro r
  have hrN : r.val < N := lt_of_lt_of_le r.isLt (Nat.min_le_right _ _)
  by_cases hr1 : r.val < 2 * j
  · simpa [hr1] using hones ⟨r.val, hrN⟩ hr1
  · by_cases hr2 : r.val = 2 * j
    · simpa [hr1, hr2, show (⟨r.val, hrN⟩ : Fin N) = ⟨2 * j, hjN⟩ from Fin.ext hr2]
        using hzero
    · have hrk := r.isLt
      have hget : x ⟨r.val, hrN⟩ = bs[r.val - (2 * j + 1)]'(by omega) := by
        have := congrArg (fun l : List Bool => l[r.val - (2 * j + 1)]?) hdrop
        rw [List.getElem?_drop, show 2 * j + 1 + (r.val - (2 * j + 1)) = r.val by omega,
          List.getElem?_ofFn, dite_eq_left hrN,
          List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
        exact this.symm
      by_cases hr3 : r.val < 2 * j + 1 + k
      · simpa [hr1, hr2, hr3, hget] using
          hfind.2.1 (r.val - (2 * j + 1)) (by omega) (by omega)
      · have hklt : k < bs.length := by omega
        have hres : bs[r.val - (2 * j + 1)]'(by omega) = true := by
          simpa [show r.val - (2 * j + 1) = k by omega] using hfind.2.2 hklt
        simpa [hr1, hr2, hr3, hget] using hres

private theorem mem_LogspaceUniformAC_zero_findIdx_query (P : ℕ → ℕ → Bool)
    (hP : ComputableInLogSpace (fun p : ℕ × ℕ => P p.1 p.2)
      (encProd encUnary encUnary) encBool) :
    ({w : List Bool | ∃ (bs : List Bool) (j : ℕ),
      w = encProd encUnary encBits (j, bs) ∧ P j (bs.findIdx id) = true} : Language Bool) ∈
      LogspaceUniformAC 0 := by
  let M (N : ℕ) : ℕ := N * (N + 1)
  let act (N idx : ℕ) : Bool :=
    P (idx / (N + 1)) (idx % (N + 1)) &&
      decide (2 * (idx / (N + 1)) < N) &&
      decide (idx % (N + 1) ≤ N - (2 * (idx / (N + 1)) + 1))
  let lits (N idx : ℕ) : List (Fin N × Bool) :=
    let j := idx / (N + 1)
    let k := idx % (N + 1)
    List.ofFn fun r : Fin (min (2 * j + 1 + k + 1) N) =>
      (⟨r.val, lt_of_lt_of_le r.isLt (Nat.min_le_right _ _)⟩,
        if r.val < 2 * j then true else if r.val = 2 * j then false
        else if r.val < 2 * j + 1 + k then false else true)
  refine mem_LogspaceUniformAC_zero_of_dnf_range _ M act lits (by logspace)
    (decode_dnf_clause_logspace act ?_)
    (fun N x => ⟨decode_dnf_mp P N x, decode_dnf_mpr P N x⟩)
  have hj : ComputableInLogSpace (fun p : ℕ × ℕ => p.2 / (p.1 + 1))
      (encProd encUnary encUnary) encUnary := by logspace
  have hk : ComputableInLogSpace (fun p : ℕ × ℕ => p.2 % (p.1 + 1))
      (encProd encUnary encUnary) encUnary := by logspace
  have hp := hP.comp' (ComputableInLogSpace.pair hj hk)
  exact ComputableInLogSpace.bool_and (ComputableInLogSpace.bool_and hp (by logspace))
    (by logspace)

/-- Uniform `NC¹` decoding of `bs.findIdx id` (`LogspaceUniformAC 0 ⊆ LogspaceUniformNC 1`). -/
theorem maxDecode_uniform :
    BitComputableIn nc1Discipline.paramClass encBits encNat (fun bs => bs.findIdx id) := by
  refine BitComputableIn.of_ac0_to_nc1 ⟨⟨fun L => L + 1, by fun_prop, fun bs => ?_⟩, ?_, ?_⟩
  · simp only [encNat_apply, Nat.size_eq_bits_len, encBits_apply]
    have h1 : (bs.findIdx id).size ≤ bs.findIdx id + 1 :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_succ _)
    exact h1.trans (Nat.add_le_add_right (findIdx_le_length bs) 1)
  · have hP : ComputableInLogSpace (fun p : ℕ × ℕ => p.2.testBit p.1)
        (encProd encUnary encUnary) encBool :=
      (ComputableInLogSpace.bitsHeadD false |>.comp'
        (ComputableInLogSpace.bitsDrop'
          (ComputableInLogSpace.unaryToBinary
            (ComputableInLogSpace.snd encUnary encUnary)).encoding_comp
          (ComputableInLogSpace.fst encUnary encUnary))).congr_fun fun p => by
        simp only [encNat_apply, List.headD_eq_head?, List.head?_drop,
          ← List.getD_eq_getElem?_getD, bits_getD_eq_testBit]
    have hlang : outputBitLanguage encBits encNat (fun bs => bs.findIdx id) =
        {w | ∃ (bs : List Bool) (j : ℕ),
          w = encProd encUnary encBits (j, bs) ∧ (bs.findIdx id).testBit j = true} := by
      ext w
      simp only [outputBitLanguage, encBitQuery, encNat_apply, getElem?_bits_eq_some_true_iff]
    rw [hlang]
    exact mem_LogspaceUniformAC_zero_findIdx_query (fun j k => k.testBit j) hP
  · have hQ : ComputableInLogSpace (fun p : ℕ × ℕ => decide (p.1 < p.2.size))
        (encProd encUnary encUnary) encBool := by logspace
    have hlang : outputLenLanguage encBits encNat (fun bs => bs.findIdx id) =
        {w | ∃ (bs : List Bool) (j : ℕ),
          w = encProd encUnary encBits (j, bs) ∧ decide (j < (bs.findIdx id).size) = true} := by
      ext w
      simp only [outputLenLanguage, encBitQuery, encNat_apply, Nat.size_eq_bits_len,
        decide_eq_true_eq]
    rw [hlang]
    exact mem_LogspaceUniformAC_zero_findIdx_query (fun j k => decide (j < k.size)) hQ

/-! ### Part 3: Reusable layered `TC⁰` circuit compiler (`LayeredTCSpec`) -/

private theorem toNat_wires_congr {σ : Signature} {n g : ℕ} {l₁ l₂ : Line σ n g}
    (h : l₁ = l₂) (j : Fin (σ.Arity l₁.op)) :
    (l₁.wires j).toNat = (l₂.wires (Fin.cast (congrArg (fun l => σ.Arity l.op) h) j)).toNat := by
  subst h
  rfl

private theorem wire_eq_input_of_toNat {n g : ℕ} (w : Wire n g) {i : ℕ} (hi : i < n)
    (hw : w.toNat = i) : w = .input ⟨i, hi⟩ :=
  Wire.toNat_injective (hw.trans (Wire.toNat_input ⟨i, hi⟩).symm)

private theorem wire_eq_gate_of_toNat {n g : ℕ} (w : Wire n g) {k : ℕ} (hk : n ≤ k)
    (hk' : k < n + g) (hw : w.toNat = k) : w = .gate ⟨k - n, by omega⟩ :=
  Wire.toNat_injective (by simp [hw, show n + (k - n) = k by omega])

@[simp] private theorem wire_toNat_castLE {n a b : ℕ} (h : a ≤ b) (w : Wire n a) :
    (Wire.castLE h w).toNat = w.toNat := by
  cases w <;> rfl

private structure LayeredTCSpec (D : ℕ) where
  numG : ℕ → ℕ
  maxSlot : ℕ → ℕ
  outW : ℕ → ℕ
  op : ℕ → ℕ → Unbounded.ExtOp
  wireAt : ℕ → ℕ → ℕ → ℕ
  layer : ℕ → ℕ → ℕ
  polyG : PolynomiallyBounded numG
  polyS : PolynomiallyBounded maxSlot
  outW_lt : ∀ n, outW n < n + numG n
  wireAt_lt : ∀ n (g : Fin (numG n)) (j : Fin (op n g.val).arity),
    wireAt n g.val j.val < n + g.val
  slot_le : ∀ n, ∀ g < numG n, (op n g).toNat + (op n g).arity + 2 ≤ maxSlot n
  layer_pos : ∀ n g, g < numG n → 1 ≤ layer n g
  layer_le : ∀ n g, g < numG n → layer n g ≤ D
  wire_layer_lt : ∀ n (g : Fin (numG n)) (j : Fin (op n g.val).arity),
    n ≤ wireAt n g.val j.val → layer n (wireAt n g.val j.val - n) < layer n g.val
  hnumG : ComputableInSpace numG encNat encNat fun n => (encNat n).length
  hmaxSlot : ComputableInSpace maxSlot encNat encNat fun n => (encNat n).length
  houtW : ComputableInSpace outW encNat encNat fun n => (encNat n).length
  hopNum : ComputableInSpace (fun p : ℕ × ℕ => (op p.1 p.2).toNat) (encProd encNat encNat) encNat
    fun p => (encProd encNat encNat p).length
  harity : ComputableInSpace (fun p : ℕ × ℕ => (op p.1 p.2).arity) (encProd encNat encNat) encNat
    fun p => (encProd encNat encNat p).length
  hwireAt : ComputableInSpace (fun p : (ℕ × ℕ) × ℕ => wireAt p.1.1 p.1.2 p.2)
    (encProd (encProd encNat encNat) encNat) encNat
    fun p => (encProd (encProd encNat encNat) encNat p).length

private def LayeredTCSpec.toCircuit {D : ℕ} (S : LayeredTCSpec D) (n : ℕ) :
    Circuit Unbounded.extSignature n 1 where
  size := S.numG n
  program := Program.ofLines fun k : Fin (S.numG n) =>
    ⟨S.op n k.val, fun j => Wire.ofNat (S.wireAt n k.val j.val) (S.wireAt_lt n k j)⟩
  outputs := fun _ => Wire.ofNat (S.outW n) (S.outW_lt n)

private theorem ofLines_op {σ : Signature} {n m : ℕ}
    (f : (k : Fin m) → Line σ n k.val) (k : Fin m) :
    ((Program.ofLines f).lines k).op = (f k).op := by
  rw [Program.lines_ofLines]
  rfl

private theorem ofLines_wires_toNat {σ : Signature} {n m : ℕ}
    (f : (k : Fin m) → Line σ n k.val) (k : Fin m)
    (j : Fin (σ.Arity ((Program.ofLines f).lines k).op)) :
    (((Program.ofLines f).lines k).wires j).toNat =
      ((f k).wires (Fin.cast (congrArg (fun l => σ.Arity l.op)
        (Program.lines_ofLines f k)) j)).toNat := by
  rw [toNat_wires_congr (Program.lines_ofLines f k) j]
  dsimp only [Line.mapWires, Function.comp_apply]
  exact wire_toNat_castLE k.isLt.le _

private theorem LayeredTCSpec.toCircuit_lines_op {D : ℕ} (S : LayeredTCSpec D) (n : ℕ)
    (g : Fin (S.toCircuit n).size) :
    ((S.toCircuit n).program.lines g).op = S.op n g.val := by
  cases g with
  | mk gv hgv =>
    have hgv' : gv < S.numG n := hgv
    exact ofLines_op (fun k : Fin (S.numG n) =>
      (⟨S.op n k.val, fun i => Wire.ofNat (S.wireAt n k.val i.val)
        (S.wireAt_lt n k i)⟩ : Line Unbounded.extSignature n k.val)) ⟨gv, hgv'⟩

private theorem LayeredTCSpec.toCircuit_lines_wires_toNat {D : ℕ} (S : LayeredTCSpec D)
    (n : ℕ) (g : Fin (S.toCircuit n).size)
    (j : Fin (Unbounded.extSignature.Arity ((S.toCircuit n).program.lines g).op)) :
    (((S.toCircuit n).program.lines g).wires j).toNat = S.wireAt n g.val j.val := by
  cases g with
  | mk gv hgv =>
    have hgv' : gv < S.numG n := hgv
    have hw := ofLines_wires_toNat (fun k : Fin (S.numG n) =>
      (⟨S.op n k.val, fun i => Wire.ofNat (S.wireAt n k.val i.val)
        (S.wireAt_lt n k i)⟩ : Line Unbounded.extSignature n k.val)) ⟨gv, hgv'⟩ j
    exact hw.trans (Wire.toNat_ofNat _ _)

private theorem LayeredTCSpec.isLogspaceUniform {D : ℕ} (S : LayeredTCSpec D) :
    Circuit.IsLogspaceUniform Unbounded.encExtOp S.toCircuit := by
  unfold Circuit.IsLogspaceUniform
  have hsize : ∀ n, (S.toCircuit n).size = S.numG n := fun _ => rfl
  have hout : ∀ n, ((S.toCircuit n).outputs 0).toNat = S.outW n := fun n =>
    Wire.toNat_ofNat (S.outW n) (S.outW_lt n)
  have hop : ∀ n (g : Fin (S.toCircuit n).size),
      Unbounded.encExtOp ((S.toCircuit n).program.lines g).op =
        encUnary (S.op n g.val).toNat := fun n g => by
    rw [S.toCircuit_lines_op n g]
    rfl
  have har : ∀ n (g : Fin (S.toCircuit n).size),
      Unbounded.extSignature.Arity ((S.toCircuit n).program.lines g).op =
        (S.op n g.val).arity := fun n g => by
    rw [S.toCircuit_lines_op n g]
  have hwire : ∀ n (g : Fin (S.toCircuit n).size)
      (j : Fin (Unbounded.extSignature.Arity ((S.toCircuit n).program.lines g).op)),
      (((S.toCircuit n).program.lines g).wires j).toNat = S.wireAt n g.val j.val :=
    fun n g j => S.toCircuit_lines_wires_toNat n g j
  have hgen := @Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots
    Unbounded.extSignature Unbounded.encExtOp S.toCircuit
    S.numG S.maxSlot S.outW (fun n g => (S.op n g).toNat) (fun n g => (S.op n g).arity)
    S.wireAt S.polyG S.polyS hsize hout hop har hwire S.slot_le S.hnumG S.hmaxSlot S.houtW
    S.hopNum S.harity S.hwireAt
  exact hgen

private theorem LayeredTCSpec.depths_le_layer {D : ℕ} (S : LayeredTCSpec D) (n : ℕ) :
    ∀ g (hg : g < (S.toCircuit n).size), (S.toCircuit n).program.depths ⟨g, hg⟩ ≤ S.layer n g := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg
    have hg' : g < S.numG n := hg
    have h1 : 1 ≤ S.layer n g := S.layer_pos n g hg'
    rw [Program.depths_eq_depth_lines, ← Line.depthWith_one, Line.depthWith_eq_sup]
    simp only [Pi.one_apply]
    have hsup : Finset.univ.sup (fun a =>
        (S.toCircuit n).program.wireDepths (((S.toCircuit n).program.lines ⟨g, hg⟩).wires a)) ≤
        S.layer n g - 1 := by
      refine Finset.sup_le fun a _ => ?_
      let k : Fin (S.numG n) := ⟨g, hg'⟩
      let j : Fin (S.op n k.val).arity :=
        Fin.cast (congrArg Unbounded.ExtOp.arity (S.toCircuit_lines_op n ⟨g, hg⟩)) a
      have hwa : (((S.toCircuit n).program.lines ⟨g, hg⟩).wires a).toNat =
          S.wireAt n g j.val := S.toCircuit_lines_wires_toNat n ⟨g, hg⟩ a
      have hjlt : S.wireAt n g j.val < n + g := S.wireAt_lt n k j
      by_cases hn : S.wireAt n g j.val < n
      · rw [wire_eq_input_of_toNat _ hn hwa]; simp [Program.wireDepths]
      · have hge : n ≤ S.wireAt n g j.val := Nat.le_of_not_lt hn
        rw [wire_eq_gate_of_toNat _ hge (hjlt.trans (Nat.add_lt_add_left hg n)) hwa]
        simp only [Program.wireDepths, Wire.elim_gate]
        have hltg : S.wireAt n g j.val - n < g := by omega
        have hlay : S.layer n (S.wireAt n g j.val - n) < S.layer n g := S.wire_layer_lt n k j hge
        exact (ih (S.wireAt n g j.val - n) hltg (hltg.trans hg)).trans (by omega)
    exact (Nat.add_le_add_right hsup 1).trans (by omega)

private theorem LayeredTCSpec.depth_le {D : ℕ} (S : LayeredTCSpec D) (n : ℕ) :
    (S.toCircuit n).depth ≤ D := by
  rw [← Circuit.depthWith_one, Circuit.depthWith_le_iff]
  intro j
  rw [Program.wireDepthsWith_one]
  dsimp [toCircuit]
  by_cases hn : S.outW n < n
  · rw [wire_eq_input_of_toNat _ hn (Wire.toNat_ofNat _ _)]; simp [Program.wireDepths]
  · have hge : n ≤ S.outW n := Nat.le_of_not_lt hn
    have hout_lt := S.outW_lt n
    have hsz : (S.toCircuit n).size = S.numG n := rfl
    rw [wire_eq_gate_of_toNat _ hge hout_lt (Wire.toNat_ofNat _ _)]
    simp only [Program.wireDepths, Wire.elim_gate]
    exact (S.depths_le_layer n (S.outW n - n) (by omega)).trans (S.layer_le n _ (by omega))

private theorem extInterpretation_op_eq (G : ∀ m, BooleanFunction m) {op₁ op₂ : Unbounded.ExtOp}
    (hop : op₁ = op₂) (f : ℕ → Bool) :
    Unbounded.extInterpretation G op₁ (fun j => f j.val) =
      Unbounded.extInterpretation G op₂ (fun j => f j.val) := by
  subst hop
  rfl

private theorem LayeredTCSpec.trace_eq {D : ℕ} (S : LayeredTCSpec D) (n : ℕ) (x : BitString n)
    (val : ℕ → Bool) (hval_in : ∀ i : Fin n, val i.val = x i)
    (hval_gate : ∀ g : Fin (S.numG n), val (n + g.val) =
      Unbounded.extInterpretation majority (S.op n g.val)
        (fun j => val (S.wireAt n g.val j.val))) :
    ∀ w (hw : w < n + (S.toCircuit n).size),
      (S.toCircuit n).program.trace (Unbounded.extInterpretation majority) x
        (Wire.ofNat w hw) = val w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hn : w < n
    · rw [wire_eq_input_of_toNat _ hn (Wire.toNat_ofNat _ _)]
      simpa [Program.trace] using (hval_in ⟨w, hn⟩).symm
    · have hge : n ≤ w := Nat.le_of_not_lt hn
      have hw' : w < n + S.numG n := hw
      let g' : Fin (S.toCircuit n).size := ⟨w - n, by omega⟩
      let g : Fin (S.numG n) := ⟨w - n, by omega⟩
      rw [wire_eq_gate_of_toNat _ hge hw (Wire.toNat_ofNat _ _), Program.trace_gate]
      have hstep := hval_gate g
      have hwa : ∀ j,
          (((S.toCircuit n).program.lines g').wires j).toNat = S.wireAt n g'.val j.val :=
        fun j => S.toCircuit_lines_wires_toNat n g' j
      have hg' : n + g'.val = w := Nat.add_sub_of_le hge
      have h1 : ∀ j, (S.toCircuit n).program.trace (Unbounded.extInterpretation majority) x
          (((S.toCircuit n).program.lines g').wires j) = val (S.wireAt n g'.val j.val) :=
        fun j => by
          have hj_ar : j.val < (S.op n g'.val).arity :=
            lt_of_lt_of_eq j.isLt (congrArg Unbounded.ExtOp.arity (S.toCircuit_lines_op n g'))
          have hltw : S.wireAt n g'.val j.val < w :=
            (S.wireAt_lt n ⟨g'.val, g'.isLt⟩ ⟨j.val, hj_ar⟩).trans_eq hg'
          have hw_eq : ((S.toCircuit n).program.lines g').wires j =
              Wire.ofNat (S.wireAt n g'.val j.val) (hltw.trans hw) :=
            Wire.toNat_injective ((hwa j).trans (Wire.toNat_ofNat _ _).symm)
          rw [hw_eq]
          exact ih _ hltw (hltw.trans hw)
      have hrhs :
          (Unbounded.extInterpretation majority ((S.toCircuit n).program.lines g').op fun j =>
            (S.toCircuit n).program.trace (Unbounded.extInterpretation majority) x
              (((S.toCircuit n).program.lines g').wires j)) =
          Unbounded.extInterpretation majority (S.op n g.val)
            (fun j => val (S.wireAt n g.val j.val)) := by
        rw [funext h1]
        exact extInterpretation_op_eq majority (S.toCircuit_lines_op n g')
          (fun k => val (S.wireAt n g.val k))
      rw [show n + g.val = w from hg'] at hstep
      exact hrhs.trans hstep.symm

private theorem LayeredTCSpec.mem_logspaceUniformTC_zero {D : ℕ} (S : LayeredTCSpec D)
    (L : Language Bool) (val : ∀ n, BitString n → ℕ → Bool)
    (hval_in : ∀ n (x : BitString n) (i : Fin n), val n x i.val = x i)
    (hval_gate : ∀ n (x : BitString n) (g : Fin (S.numG n)), val n x (n + g.val) =
      Unbounded.extInterpretation majority (S.op n g.val)
        (fun j => val n x (S.wireAt n g.val j.val)))
    (hout : ∀ n (x : BitString n), val n x (S.outW n) = true ↔ List.ofFn x ∈ L) :
    L ∈ LogspaceUniformTC 0 := by
  refine ⟨S.toCircuit, S.isLogspaceUniform, D, fun n => ⟨?_, ?_⟩⟩
  · refine Circuit.computes_single_iff.mpr fun x => ?_
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, ← hout n x]
    change (S.toCircuit n).program.trace (Unbounded.extInterpretation majority) x
        (Wire.ofNat (S.outW n) (S.outW_lt n)) = true ↔ _
    rw [S.trace_eq n x (val n x) (hval_in n x) (hval_gate n x) (S.outW n) (S.outW_lt n)]
  · simpa using S.depth_le n

/-! ### Part 4: Pure frame parsing, binary comparison, and rational encoding lemmas -/

private theorem foldr_bit_lt_msb_aux {L : ℕ} (a b : Fin L → Bool)
    (ha : (List.ofFn a).foldr Nat.bit 0 = (List.ofFn b).foldr Nat.bit 0) : a = b := by
  induction L with
  | zero => exact funext fun i => i.elim0
  | succ L ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.foldr_cons, List.foldr_cons, Nat.bit_val,
      Nat.bit_val] at ha
    have h0 : a 0 = b 0 := by
      have ha' := ha
      cases h1 : a 0 <;> cases h2 : b 0 <;> simp [h1, h2] at ha' <;> first | rfl | omega
    rw [h0] at ha
    have htail := ih (fun j => a j.succ) (fun j => b j.succ) (by omega)
    exact funext fun j => Fin.cases h0 (fun j => congrFun htail j) j

private theorem foldr_bit_lt_iff_msb {L : ℕ} (a b : Fin L → Bool) :
    (List.ofFn a).foldr Nat.bit 0 < (List.ofFn b).foldr Nat.bit 0 ↔
      ∃ i : Fin L, a i = false ∧ b i = true ∧ ∀ j : Fin L, i < j → a j = b j := by
  induction L with
  | zero => simp
  | @succ L ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.foldr_cons, List.foldr_cons, Nat.bit_val, Nat.bit_val]
    have h2 : 2 * (List.ofFn fun j : Fin L => a j.succ).foldr Nat.bit 0 + (a 0).toNat <
        2 * (List.ofFn fun j : Fin L => b j.succ).foldr Nat.bit 0 + (b 0).toNat ↔
        ((List.ofFn fun j : Fin L => a j.succ).foldr Nat.bit 0 <
          (List.ofFn fun j : Fin L => b j.succ).foldr Nat.bit 0) ∨
        ((List.ofFn fun j : Fin L => a j.succ).foldr Nat.bit 0 =
          (List.ofFn fun j : Fin L => b j.succ).foldr Nat.bit 0 ∧
          a 0 = false ∧ b 0 = true) := by
      cases a 0 <;> cases b 0 <;> simp <;> omega
    rw [h2, ih (fun j => a j.succ) (fun j => b j.succ)]
    constructor
    · rintro (⟨i, h1, h2, h3⟩ | ⟨heq, ha0, hb0⟩)
      · exact ⟨i.succ, h1, h2, fun j hj => Fin.cases (fun h => absurd h (Fin.not_lt_zero _))
          (fun j hj => h3 j (Fin.succ_lt_succ_iff.mp hj)) j hj⟩
      · have htail := foldr_bit_lt_msb_aux _ _ heq
        exact ⟨0, ha0, hb0, fun j hj => Fin.cases (fun h => absurd h (Fin.not_lt_zero _))
          (fun j _ => congrFun htail j) j hj⟩
    · rintro ⟨i, ha, hb, hall⟩
      cases i using Fin.cases with
      | zero =>
        refine Or.inr ⟨congrArg (List.foldr Nat.bit 0) (congrArg List.ofFn (funext fun j => ?_)),
          ha, hb⟩
        exact hall j.succ (Fin.succ_pos _)
      | succ i => exact Or.inl ⟨i, ha, hb, fun j hj => hall j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩

private theorem foldr_bit_le_const_iff {L : ℕ} (a : Fin L → Bool) (B : ℕ) (hBL : B < 2 ^ L) :
    (List.ofFn a).foldr Nat.bit 0 ≤ B ↔
      (∀ i : Fin L, a i = B.testBit i.val) ∨
        ∃ i : Fin L, a i = false ∧ B.testBit i.val = true ∧
          ∀ j : Fin L, i < j → a j = B.testBit j.val := by
  let b : Fin L → Bool := fun j => B.testBit j.val
  have hb : (List.ofFn b).foldr Nat.bit 0 = B := by
    rw [List.ofFn_eq_map]
    simpa [b, ← List.map_coe_finRange_eq_range, List.map_map, Function.comp_def] using
      Nat.foldr_bit_testBit (n := B) (K := L) (Nat.size_le.mpr hBL)
  nth_rw 1 [← hb]
  rw [le_iff_eq_or_lt, foldr_bit_lt_iff_msb a b]
  exact or_congr ⟨fun heq i => congrFun (foldr_bit_lt_msb_aux a b heq) i,
    fun h => congrArg (List.foldr Nat.bit 0) (congrArg List.ofFn (funext h))⟩ Iff.rfl

private theorem delimit_eq_ofFn_bits {w : List Bool} :
    delimit w = (List.ofFn fun i : Fin (2 * w.length + 1) =>
      if i.val = 2 * w.length then false
      else if i.val % 2 = 0 then true
      else w.getD (i.val / 2) false) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [delimit_cons, ih]
    refine List.ext_getElem (by simp) fun r hr₁ hr₂ => ?_
    have hr : r < 2 * (w.length + 1) + 1 := by
      simpa only [List.length_ofFn, List.length_cons] using hr₂
    rcases r with _ | _ | r
    · simp
    · simp [show 1 ≠ 2 * (w.length + 1) by omega]
    · simp only [List.length_cons, List.getElem_cons_succ, List.getElem_ofFn]
      have h1 : (r + 2 = 2 * (w.length + 1)) ↔ (r = 2 * w.length) := by omega
      have h2 : ((r + 2) % 2 = 0) ↔ (r % 2 = 0) := by omega
      have h3 : (r + 2) / 2 = r / 2 + 1 := by omega
      simp only [h1, h2, h3]
      split_ifs with ha hb <;> simp [List.getD_eq_getElem?_getD]

private def uBit (u : List Bool) (i : ℕ) : Bool :=
  if i = 0 then false else u.getD (i - 1) false

private def IsTerm1 (u : List Bool) (p : ℕ) : Prop :=
  1 ≤ p ∧ p ≤ u.length ∧ uBit u p = false ∧
    ∃ q < p, uBit u q = false ∧ (∀ r, q < r → r < p → uBit u r = true) ∧ (p - q) % 2 = 1

private theorem isTerm1_prefix_even (u : List Bool) {p : ℕ}
    (hmin : ∀ r, 1 ≤ r → r < p → ¬ IsTerm1 u r) (hpL : p ≤ u.length) :
    ∀ r, 1 ≤ r → r < p → r % 2 = 1 → uBit u r = true := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr1 hrp hodd
    by_contra hfalse
    have hrf : uBit u r = false := Bool.eq_false_iff.mpr hfalse
    let S : Finset ℕ := (Finset.range r).filter fun q => uBit u q = false
    have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr1, rfl⟩
    let q := S.max' ⟨0, h0⟩
    have hqr : q < r := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)).1
    have hqf : uBit u q = false := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)).2
    have hbtw : ∀ t, q < t → t < r → uBit u t = true := fun t hqt htr => by
      by_contra ht
      exact Nat.not_lt.mpr (Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htr,
        Bool.eq_false_iff.mpr ht⟩)) hqt
    have hqpar : q % 2 = 0 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · by_contra hq1
        exact absurd (ih q hqr (by omega) (hqr.trans hrp) (by omega)) (by simp [hqf])
    exact hmin r hr1 hrp ⟨hr1, hrp.le.trans hpL, hrf, q, hqr, hqf, hbtw, by omega⟩

private theorem isTerm1_prefix_frame (u : List Bool) {p : ℕ} (hp : IsTerm1 u p)
    (hmin : ∀ r, 1 ≤ r → r < p → ¬ IsTerm1 u r) :
    p % 2 = 1 ∧ (∀ r, 1 ≤ r → r < p → r % 2 = 1 → uBit u r = true) ∧
      ∀ j, p < j → j ≤ u.length → (IsTerm1 u j ↔ IsTerm1 (u.drop p) (j - p)) := by
  have heven := isTerm1_prefix_even u hmin hp.2.1
  obtain ⟨hp1, hpL, hpf, q, hqp, hqf, _, hpar⟩ := hp
  have hqpar : q % 2 = 0 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · by_contra hq1
      exact absurd (heven q (by omega) hqp (by omega)) (by simp [hqf])
  refine ⟨by omega, heven, fun j hjp hjL => ?_⟩
  have drop_uBit : ∀ t, p ≤ t → uBit u t = uBit (u.drop p) (t - p) := fun t hpt => by
    by_cases htp : t = p
    · subst htp; rw [hpf]; simp [uBit]
    · simp only [uBit, show t ≠ 0 by omega, show t - p ≠ 0 by omega, ↓reduceIte,
        List.getD_eq_getElem?_getD, List.getElem?_drop]
      congr 2; omega
  constructor
  · rintro ⟨_, _, hjf, q', hq'j, hq'f, hq'b, hq'p⟩
    have hpq' : p ≤ q' := by
      by_contra hlt
      exact absurd (hq'b p (by omega) hjp) (by simp [hpf])
    refine ⟨by omega, by simp; omega, by rwa [← drop_uBit j hjp.le], q' - p, by omega,
      by rwa [← drop_uBit q' hpq'], fun t ht1 ht2 => ?_, by omega⟩
    have := hq'b (p + t) (by omega) (by omega)
    rwa [drop_uBit (p + t) (by omega), Nat.add_sub_cancel_left] at this
  · rintro ⟨_, _, hjf, q', hq'j, hq'f, hq'b, hq'p⟩
    refine ⟨by omega, hjL, by rwa [drop_uBit j hjp.le], p + q', by omega,
      by rw [drop_uBit (p + q') (by omega), Nat.add_sub_cancel_left]; exact hq'f,
      fun t ht1 ht2 => ?_, by omega⟩
    have := hq'b (t - p) (by omega) (by omega)
    rwa [← drop_uBit t (by omega)] at this

private theorem take_eq_delimit_of_prefix_frame (u : List Bool) {p : ℕ} (hp : IsTerm1 u p)
    (hp_odd : p % 2 = 1) (heven : ∀ r, 1 ≤ r → r < p → r % 2 = 1 → uBit u r = true) :
    u.take p = delimit (List.ofFn fun i : Fin ((p - 1) / 2) => u[2 * i.val + 1]'(by
      have := hp.2.1; omega)) := by
  have hp1 := hp.1
  have hpL := hp.2.1
  have hpf := hp.2.2.1
  have h2w : 2 * ((p - 1) / 2) = p - 1 := by omega
  rw [delimit_eq_ofFn_bits]
  refine List.ext_getElem (by simp; omega) fun r hr₁ _ => ?_
  have hrp : r < p := by simp only [List.length_take, lt_min_iff] at hr₁; exact hr₁.1
  simp only [List.getElem_take, List.getElem_ofFn, List.length_ofFn, h2w, Fin.val_cast,
    List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · have hup := hpf
    simp only [uBit, show p ≠ 0 by omega, ↓reduceIte, List.getD_eq_getElem?_getD] at hup
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hup
    subst h1; exact hup
  · have hur := heven (r + 1) (by omega) (by omega) (by omega)
    simp only [uBit, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, List.getD_eq_getElem?_getD] at hur
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hur
    exact hur
  · have hi : r / 2 < (p - 1) / 2 := by omega
    rw [List.getElem?_ofFn, dite_eq_left hi, Option.getD_some]
    dsimp only; congr 1; omega

private theorem prefix_word_eq_encIntBin (u : List Bool) {p : ℕ} (hp : IsTerm1 u p)
    (hp5 : 5 ≤ p) (hp_odd : p % 2 = 1) (heven : ∀ r, 1 ≤ r → r < p → r % 2 = 1 → uBit u r = true)
    (hw0 : uBit u 2 = false) (hwlast : uBit u (p - 1) = true) :
    ∃ m : ℕ, 0 < m ∧ u.take p = delimit (encIntBin (m : ℤ)) := by
  have hpL := hp.2.1
  let d := (p - 1) / 2
  let front : List Bool := List.ofFn fun i : Fin (d - 2) => u[2 * i.val + 3]'(by omega)
  let m : ℕ := front.foldr Nat.bit 1
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (Nat.foldr_bit_one_ne_zero front)
  refine ⟨m, hm_pos,
    (take_eq_delimit_of_prefix_frame u hp hp_odd heven).trans (congrArg delimit ?_)⟩
  rw [encIntBin_natCast, Nat.bits_foldr_bit_one front]
  refine List.ext_getElem (by simp [front, d]; omega) fun i hi₁ _ => ?_
  have hid : i < d := by simpa [d] using hi₁
  rcases i with _ | i
  · simp only [List.getElem_ofFn, Nat.mul_zero, zero_add, List.getElem_cons_zero]
    simp only [uBit, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub,
      List.getD_eq_getElem?_getD] at hw0
    rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at hw0
  · by_cases hilt : i < d - 2
    · simp [front, List.getElem_append_left, hilt, show 2 * (i + 1) + 1 = 2 * i + 3 by omega]
    · have hid2 : i = d - 2 := by omega
      subst hid2
      have hfr : front.length = d - 2 := List.length_ofFn
      simp only [List.getElem_cons_succ, List.getElem_append_right hfr.le, hfr, Nat.sub_self,
        List.getElem_singleton, List.getElem_ofFn]
      simp only [uBit, show p - 1 ≠ 0 by omega, ↓reduceIte, List.getD_eq_getElem?_getD] at hwlast
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hwlast
      simpa [show 2 * (d - 2 + 1) + 1 = p - 1 - 1 by omega] using hwlast

private theorem drop_good_of_prefix (u : List Bool) {p : ℕ} (hp : IsTerm1 u p)
    (hshift : ∀ j, p < j → j ≤ u.length → (IsTerm1 u j ↔ IsTerm1 (u.drop p) (j - p)))
    (hgood : ∀ s p', s ≤ p' → (s = 1 ∨ IsTerm1 u (s - 1)) → IsTerm1 u p' →
      (∀ r, s ≤ r → r < p' → ¬ IsTerm1 u r) →
      s + 4 ≤ p' ∧ uBit u (s + 1) = false ∧ uBit u (p' - 1) = true) :
    ∀ s' p', s' ≤ p' → (s' = 1 ∨ IsTerm1 (u.drop p) (s' - 1)) → IsTerm1 (u.drop p) p' →
      (∀ r', s' ≤ r' → r' < p' → ¬ IsTerm1 (u.drop p) r') →
      s' + 4 ≤ p' ∧ uBit (u.drop p) (s' + 1) = false ∧ uBit (u.drop p) (p' - 1) = true := by
  intro s' p' hs'p' hs' hp' hmin'
  have hp'_pos : 1 ≤ p' := hp'.1
  have hp'_le : p' ≤ (u.drop p).length := hp'.2.1
  have hp_pos : 1 ≤ p := hp.1
  have hp_le : p ≤ u.length := hp.2.1
  have hs'_pos : 1 ≤ s' := by
    rcases hs' with rfl | h <;> [exact le_rfl; exact by have := h.1; omega]
  have hs_orig : p + s' = 1 ∨ IsTerm1 u (p + s' - 1) := by
    rcases hs' with rfl | h
    · exact Or.inr (by simpa using hp)
    · right
      have h1 := h.1
      have h2 := h.2.1
      rw [List.length_drop] at h2
      exact (hshift (p + s' - 1) (by omega) (by omega)).mpr
        (by simpa [show p + s' - 1 - p = s' - 1 by omega] using h)
  have hp_orig : IsTerm1 u (p + p') :=
    (hshift (p + p') (by omega) (by rw [List.length_drop] at hp'_le; omega)).mpr
      (by simpa using hp')
  have hmin_orig : ∀ r, p + s' ≤ r → r < p + p' → ¬ IsTerm1 u r := fun r hr1 hr2 htr =>
    hmin' (r - p) (by omega) (by omega)
      ((hshift r (by omega) (by rw [List.length_drop] at hp'_le; omega)).mp htr)
  have hg := hgood (p + s') (p + p') (by omega) hs_orig hp_orig hmin_orig
  have drop_uBit : ∀ t, 1 ≤ t → uBit (u.drop p) t = uBit u (p + t) := fun t ht => by
    simp only [uBit, show t ≠ 0 by omega, show p + t ≠ 0 by omega, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2; omega
  exact ⟨by omega,
    (drop_uBit (s' + 1) (by omega)).trans (by simpa [Nat.add_assoc] using hg.2.1),
    (drop_uBit (p' - 1) (by omega)).trans (by simpa [show p + (p' - 1) = p + p' - 1 by omega] using
      hg.2.2)⟩

private theorem parse_encIntList_of_isTerm1 :
    ∀ n (u : List Bool), u.length = n → u ≠ [] → IsTerm1 u u.length →
      (∀ s p, s ≤ p → (s = 1 ∨ IsTerm1 u (s - 1)) → IsTerm1 u p →
        (∀ r, s ≤ r → r < p → ¬ IsTerm1 u r) →
        s + 4 ≤ p ∧ uBit u (s + 1) = false ∧ uBit u (p - 1) = true) →
      ∃ entries : List ℤ, entries ≠ [] ∧ (∀ z ∈ entries, 0 < z) ∧ u = encIntList entries := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu_len hne hend hgood
    classical
    let S : Finset ℕ := (Finset.Icc 1 u.length).filter (fun p => IsTerm1 u p)
    have hS : S.Nonempty :=
      ⟨u.length, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hend.1, le_rfl⟩, hend⟩⟩
    let p := S.min' hS
    have hp : IsTerm1 u p := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hmin : ∀ r, 1 ≤ r → r < p → ¬ IsTerm1 u r := fun r hr1 hrp htr =>
      Nat.not_lt.mpr (Finset.min'_le S r (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1,
        hrp.le.trans hp.2.1⟩, htr⟩)) hrp
    obtain ⟨hp_odd, heven, hshift⟩ := isTerm1_prefix_frame u hp hmin
    have hgp := hgood 1 p hp.1 (Or.inl rfl) hp hmin
    obtain ⟨m, hm_pos, htake⟩ := prefix_word_eq_encIntBin u hp hgp.1 hp_odd heven hgp.2.1 hgp.2.2
    by_cases hpend : p = u.length
    · refine ⟨[(m : ℤ)], List.cons_ne_nil _ _, fun z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact_mod_cast hm_pos, ?_⟩
      rw [← List.take_of_length_le hpend.ge, htake]
      simp [encIntList, encList_cons, encList_nil]
    · have hplt : p < u.length := lt_of_le_of_ne hp.2.1 hpend
      have hdrop_ne : u.drop p ≠ [] := by simp; omega
      have hdrop_end : IsTerm1 (u.drop p) (u.drop p).length := by
        rw [List.length_drop, ← hshift u.length hplt le_rfl]; exact hend
      obtain ⟨rest, _, hrest_pos, hrest_eq⟩ := ih (u.drop p).length (by simp; omega)
        (u.drop p) rfl hdrop_ne hdrop_end (drop_good_of_prefix u hp hshift hgood)
      refine ⟨(m : ℤ) :: rest, List.cons_ne_nil _ _, fun z hz => ?_, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hmem
        · exact_mod_cast hm_pos
        · exact hrest_pos z hmem
      · rw [← List.take_append_drop p u, htake, hrest_eq, encIntList, encList_cons]

private theorem isTerm1_delimit_append {w rest : List Bool} (_hw : w ≠ []) :
    ∀ p, IsTerm1 (delimit w ++ rest) p ↔
      p = (delimit w).length ∨
        ((delimit w).length < p ∧ IsTerm1 rest (p - (delimit w).length)) := by
  let dw := delimit w
  have hdw_len : dw.length = 2 * w.length + 1 := length_delimit w
  change ∀ p, IsTerm1 (dw ++ rest) p ↔
    p = dw.length ∨ (dw.length < p ∧ IsTerm1 rest (p - dw.length))
  have heven : ∀ r, 1 ≤ r → r < dw.length → r % 2 = 1 → uBit (dw ++ rest) r = true := by
    intro r hr1 hrL hodd
    simp only [uBit, show r ≠ 0 by omega, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
      Option.getD_some]
    simp only [dw, delimit_eq_ofFn_bits, List.getElem_ofFn]
    simp [show r - 1 ≠ 2 * w.length by omega, show (r - 1) % 2 = 0 by omega]
  have hterm_dw : IsTerm1 (dw ++ rest) dw.length := by
    let S : Finset ℕ := (Finset.range dw.length).filter fun q => uBit (dw ++ rest) q = false
    have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩
    let q := S.max' ⟨0, h0⟩
    obtain ⟨hq_lt, hqf⟩ := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)
    rw [Finset.mem_range] at hq_lt
    have hq_even : q % 2 = 0 := by
      by_contra hq1
      exact Bool.noConfusion ((heven q (by omega) hq_lt (by omega)).symm.trans hqf)
    have hdw_end : uBit (dw ++ rest) dw.length = false := by
      simp only [uBit, show dw.length ≠ 0 by omega, ↓reduceIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
        Option.getD_some]
      simp only [dw, delimit_eq_ofFn_bits, List.getElem_ofFn, List.length_ofFn,
        show 2 * w.length + 1 - 1 = 2 * w.length by omega, ↓reduceIte]
    refine ⟨by omega, by simp, hdw_end, q, hq_lt, hqf, fun r hqr hrdw => ?_, by omega⟩
    by_contra hr
    exact Nat.not_lt.mpr (Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrdw,
      Bool.eq_false_iff.mpr hr⟩)) hqr
  have hno_early : ∀ r, 1 ≤ r → r < dw.length → ¬ IsTerm1 (dw ++ rest) r := by
    intro r hr1 hrL htr
    obtain ⟨_, _, hrf, q, hqr, hqf, _, hpar⟩ := htr
    have hq_even : q % 2 = 0 := by
      by_contra hq1
      exact absurd (heven q (by omega) (hqr.trans hrL) (by omega)) (by simp [hqf])
    exact absurd (heven r hr1 hrL (by omega)) (by simp [hrf])
  have hshift := (isTerm1_prefix_frame (dw ++ rest) hterm_dw hno_early).2.2
  intro p
  rcases lt_trichotomy p dw.length with hlt | rfl | hgt
  · refine ⟨fun h => absurd h (hno_early p h.1 hlt), ?_⟩
    rintro (h | ⟨h1, _⟩) <;> omega
  · exact ⟨fun _ => Or.inl rfl, fun _ => hterm_dw⟩
  · have hdrop : (dw ++ rest).drop dw.length = rest := List.drop_left' rfl
    refine ⟨fun h => Or.inr ⟨hgt, ?_⟩, ?_⟩
    · have := (hshift p hgt h.2.1).mp h
      rwa [hdrop] at this
    · rintro (h | ⟨_, hr⟩)
      · omega
      · have hrlen : p - dw.length ≤ rest.length := hr.2.1
        have hle : p ≤ (dw ++ rest).length := by
          rw [List.length_append]
          omega
        rw [hshift p hgt hle, hdrop]
        exact hr

private theorem nat_bits_two : (2 : ℕ).bits = [false, true] := by
  rw [show (2 : ℕ) = Nat.bit false 1 from rfl, Nat.bits_append_bit 1 false (by decide)]
  simp

private theorem nat_bits_three : (3 : ℕ).bits = [true, true] := by
  rw [show (3 : ℕ) = Nat.bit true 1 from rfl, Nat.bits_append_bit 1 true (by decide)]
  simp

private theorem delimit_encRat_two :
    delimit (encRat 2) =
      [true, true, true, false, true, true, true, false,
       true, true, true, true, true, false, true, true, false] := by
  have hnum : (2 : ℚ).num = (2 : ℤ) := rfl
  have hden : (2 : ℚ).den = 1 := rfl
  simp only [encRat_apply, encRatData, encProd_apply, encIntBin_apply, hnum, hden,
    show decide ((2 : ℤ) < 0) = false from rfl, show (2 : ℤ).natAbs = 2 from rfl,
    encNat_apply, nat_bits_two, show (1 : ℕ).bits = [true] from rfl, delimit_eq,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append]

private theorem delimit_encRat_three :
    delimit (encRat 3) =
      [true, true, true, false, true, true, true, true,
       true, true, true, true, true, false, true, true, false] := by
  have hnum : (3 : ℚ).num = (3 : ℤ) := rfl
  have hden : (3 : ℚ).den = 1 := rfl
  simp only [encRat_apply, encRatData, encProd_apply, encIntBin_apply, hnum, hden,
    show decide ((3 : ℤ) < 0) = false from rfl, show (3 : ℤ).natAbs = 3 from rfl,
    encNat_apply, nat_bits_three, show (1 : ℕ).bits = [true] from rfl, delimit_eq,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append]

private theorem rat_inv_natCast_num_den {m : ℕ} (hm : 0 < m) :
    ((m : ℚ)⁻¹).num = 1 ∧ ((m : ℚ)⁻¹).den = m := by
  let r : ℚ := ⟨1, m, hm.ne', Nat.coprime_one_left m⟩
  have hmul : r * (m : ℚ) = 1 := by
    rw [Rat.mul_def', Rat.mkRat_eq_divInt]
    change Rat.divInt (1 * (m : ℚ).num) (m * (m : ℚ).den) = 1
    simp only [Rat.num_natCast, Rat.den_natCast, one_mul, Rat.divInt_eq_div,
      Int.cast_natCast, Nat.cast_one, mul_one]
    exact div_self ((Nat.cast_ne_zero (R := ℚ)).mpr hm.ne')
  have hEq : (m : ℚ)⁻¹ = r := (eq_inv_of_mul_eq_one_left hmul).symm
  exact ⟨congrArg Rat.num hEq, congrArg Rat.den hEq⟩

/-! ### Part 5: Shared 22-layer `TC⁰` builder for `MAX` and `BoundedMaxInstance` -/

private abbrev U5 := (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)
private abbrev encU5 : U5 ↪ List Bool :=
  encProd (encProd encNat encNat) (encProd (encProd encNat encNat) encNat)

private def pack4 (N a b c d : ℕ) : ℕ :=
  a + (N + 4) * (b + (N + 4) * (c + (N + 4) * d))

private def stride4 (N : ℕ) : ℕ := (N + 4) ^ 4

private theorem stride4_pos (N : ℕ) : 0 < stride4 N := by
  dsimp [stride4]; positivity

private def wire4 (N l a b c d : ℕ) : ℕ :=
  N + l * stride4 N + pack4 N a b c d

private def constTrueW (N : ℕ) : ℕ := wire4 N 0 0 0 0 0
private def constFalseW (N : ℕ) : ℕ := wire4 N 0 1 0 0 0
private def negInputW (N i : ℕ) : ℕ := wire4 N 0 2 i 0 0

private def delimit2BitNat (r : ℕ) : ℕ :=
  if r = 3 then 0 else if r = 7 then 0 else if r = 13 then 0 else if r = 16 then 0 else 1

private theorem pack4_lt_stride4 {N a b c d : ℕ} (ha : a < N + 4) (hb : b < N + 4)
    (hc : c < N + 4) (hd : d < N + 4) : pack4 N a b c d < stride4 N := by
  dsimp only [pack4, stride4]
  have h1 : c + (N + 4) * d < (N + 4) * (N + 4) := by nlinarith
  have h2 : b + (N + 4) * (c + (N + 4) * d) < (N + 4) * ((N + 4) * (N + 4)) := by nlinarith
  have h3 : a + (N + 4) * (b + (N + 4) * (c + (N + 4) * d)) <
      (N + 4) * ((N + 4) * ((N + 4) * (N + 4))) := by nlinarith
  simpa [pow_succ, Nat.mul_assoc] using h3

private theorem unpack4_pack4 {N a b c d : ℕ} (ha : a < N + 4) (hb : b < N + 4)
    (hc : c < N + 4) (_hd : d < N + 4) :
    let idx := pack4 N a b c d
    idx % (N + 4) = a ∧ (idx / (N + 4)) % (N + 4) = b ∧
    (idx / ((N + 4) * (N + 4))) % (N + 4) = c ∧
    idx / ((N + 4) * (N + 4) * (N + 4)) = d := by
  let M := N + 4
  have hM : 0 < M := by omega
  have h1 : (a + M * (b + M * (c + M * d))) % M = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hdiv1 : (a + M * (b + M * (c + M * d))) / M = b + M * (c + M * d) := by
    rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt ha, Nat.zero_add]
  have h2 : (b + M * (c + M * d)) % M = b := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have hdiv2 : (a + M * (b + M * (c + M * d))) / (M * M) = c + M * d := by
    rw [← Nat.div_div_eq_div_mul, hdiv1, Nat.add_mul_div_left _ _ hM,
      Nat.div_eq_of_lt hb, Nat.zero_add]
  have h3 : (c + M * d) % M = c := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have hdiv3 : (a + M * (b + M * (c + M * d))) / (M * M * M) = d := by
    rw [← Nat.div_div_eq_div_mul, hdiv2, Nat.add_mul_div_left _ _ hM,
      Nat.div_eq_of_lt hc, Nat.zero_add]
  dsimp only [pack4]
  exact ⟨h1, by rw [hdiv1, h2], by rw [hdiv2, h3], hdiv3⟩

private structure GateLayer (selfL : ℕ) where
  op : ℕ → ℕ → ℕ → ℕ → ℕ → Unbounded.ExtOp
  opNum : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  arity : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  wire : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  hop_eq : ∀ N a b c d, (op N a b c d).toNat = opNum N a b c d
  har_eq : ∀ N a b c d, (op N a b c d).arity = arity N a b c d
  har_bound : ∀ N a b c d, (op N a b c d).arity ≤ 2 * N + 5
  hwires : ∀ N a b c d j, a < N + 4 → b < N + 4 → c < N + 4 → d < N + 4 →
    j < (op N a b c d).arity →
    wire N a b c d j < N ∨
      ∃ l' a' b' c' d', l' < selfL ∧ a' < N + 4 ∧ b' < N + 4 ∧ c' < N + 4 ∧ d' < N + 4 ∧
        wire N a b c d j = wire4 N l' a' b' c' d'
  hop : ComputableInSpace (fun u : U5 => opNum u.1.1 u.1.2 u.2.1.1 u.2.1.2 u.2.2)
    encU5 encNat fun u => (encU5 u).length
  har : ComputableInSpace (fun u : U5 => arity u.1.1 u.1.2 u.2.1.1 u.2.1.2 u.2.2)
    encU5 encNat fun u => (encU5 u).length
  hwire : ComputableInSpace
    (fun u : U5 × ℕ => wire u.1.1.1 u.1.1.2 u.1.2.1.1 u.1.2.1.2 u.1.2.2 u.2)
    (encProd encU5 encNat) encNat fun u => (encProd encU5 encNat u).length

private inductive MaxTCQuery where
  | valid
  | validB (B : ℕ)
  | shape
  | shapeB (B : ℕ)
  | rescaledLen
  | rescaledBit
  | boundedLen (B : ℕ)
  | boundedBit (B : ℕ)
  | initLen
  | initBit
  | initLenB (B : ℕ)
  | initBitB (B : ℕ)

private def MaxTCQuery.bound? : MaxTCQuery → Option ℕ
  | .validB B | .shapeB B | .boundedLen B | .boundedBit B | .initLenB B | .initBitB B => some B
  | _ => none

private theorem extArity_le (op : Unbounded.ExtOp) {M : ℕ}
    (h : match op with
      | .ac .not => 1 ≤ M
      | .ac (.and m) | .ac (.or m) => m ≤ M
      | .gate m => m ≤ M) :
    op.arity ≤ M := by
  cases op with
  | ac op => cases op <;> simpa [Unbounded.ExtOp.arity, Unbounded.Op.arity] using h
  | gate m => simpa [Unbounded.ExtOp.arity] using h

private theorem lt_extArity_elim {op : Unbounded.ExtOp} {j : ℕ} (hj : j < op.arity) :
    match op with
    | .ac .not => j = 0
    | .ac (.and m) | .ac (.or m) => j < m
    | .gate m => j < m := by
  cases op with
  | ac op =>
    cases op <;> simp only [Unbounded.ExtOp.arity, Unbounded.Op.arity] at hj <;> omega
  | gate m =>
    simp only [Unbounded.ExtOp.arity] at hj; exact hj

private theorem hwires_wire4 {N selfL l' a' b' c' d' : ℕ}
    (hl : l' < selfL) (ha : a' < N + 4) (hb : b' < N + 4) (hc : c' < N + 4) (hd : d' < N + 4) :
    wire4 N l' a' b' c' d' < N ∨
      ∃ l a b c d, l < selfL ∧ a < N + 4 ∧ b < N + 4 ∧ c < N + 4 ∧ d < N + 4 ∧
        wire4 N l' a' b' c' d' = wire4 N l a b c d :=
  Or.inr ⟨l', a', b', c', d', hl, ha, hb, hc, hd, rfl⟩

private def layer0 : GateLayer 0 where
  op N a b _ _ :=
    if a = 0 then .ac (.and 0) else if a = 1 then .ac (.or 0)
    else if a = 2 ∧ b < N then .ac .not else .ac (.or 0)
  opNum N a b _ _ :=
    if decide (a = 0) then 1 else if decide (a = 1) then 2
    else if decide (a = 2) then (if decide (b < N) then 0 else 2) else 2
  arity N a b _ _ :=
    if decide (a = 0) then 0 else if decide (a = 1) then 0
    else if decide (a = 2) then (if decide (b < N) then 1 else 0) else 0
  wire _ _ b _ _ _ := b
  hop_eq N a b _ _ := by
    by_cases h0 : a = 0
    · subst h0
      simp [Unbounded.ExtOp.toNat]
    by_cases h1 : a = 1
    · subst h1
      simp [Unbounded.ExtOp.toNat]
    by_cases h2 : a = 2
    · subst h2
      by_cases hb : b < N <;> simp [hb, Unbounded.ExtOp.toNat]
    simp [h0, h1, h2, Unbounded.ExtOp.toNat]
  har_eq N a b _ _ := by
    by_cases h0 : a = 0
    · subst h0
      simp
    by_cases h1 : a = 1
    · subst h1
      simp
    by_cases h2 : a = 2
    · subst h2
      by_cases hb : b < N <;> simp [hb]
    simp [h0, h1, h2]
  har_bound N a b _ _ := by
    apply extArity_le
    split_ifs <;> omega
  hwires N a b c d j _ _ _ _ hj := by
    split_ifs at hj
    all_goals
      replace hj := lt_extArity_elim hj
      left
      omega
  hop := by space
  har := by space
  hwire := by space

private def layer1 : GateLayer 1 where
  op N a b c d :=
    if a = 0 ∧ b < N then .ac (.and (b + 1))
    else if a = 1 ∧ b < c ∧ c < N ∧ (c - b) % 2 = 1 then .ac (.and (c - b + 1))
    else if (a = 2 ∨ a = 3) ∧ b < N ∧ c < N ∧ b + d < N ∧ c + d < N then .ac (.and 2)
    else .ac (.or 0)
  opNum N a b c d :=
    if decide (a = 0) then (if decide (b < N) then 3 * (b + 1) + 1 else 2)
    else if decide (a = 1) then
      (if decide (b < c) then (if decide (c < N) then
        (if decide ((c - b) % 2 = 1) then 3 * (c - b + 1) + 1 else 2) else 2) else 2)
    else if decide (a = 2) then
      (if decide (b < N) then (if decide (c < N) then
        (if decide (b + d < N) then (if decide (c + d < N) then 7 else 2) else 2) else 2) else 2)
    else if decide (a = 3) then
      (if decide (b < N) then (if decide (c < N) then
        (if decide (b + d < N) then (if decide (c + d < N) then 7 else 2) else 2) else 2) else 2)
    else 2
  arity N a b c d :=
    if decide (a = 0) then (if decide (b < N) then b + 1 else 0)
    else if decide (a = 1) then
      (if decide (b < c) then (if decide (c < N) then
        (if decide ((c - b) % 2 = 1) then c - b + 1 else 0) else 0) else 0)
    else if decide (a = 2) then
      (if decide (b < N) then (if decide (c < N) then
        (if decide (b + d < N) then (if decide (c + d < N) then 2 else 0) else 0) else 0) else 0)
    else if decide (a = 3) then
      (if decide (b < N) then (if decide (c < N) then
        (if decide (b + d < N) then (if decide (c + d < N) then 2 else 0) else 0) else 0) else 0)
    else 0
  wire N a b c d j :=
    if decide (a = 0) then (if decide (j < b) then j else negInputW N b)
    else if decide (a = 1) then
      (if decide (j = 0) then negInputW N b
       else if decide (j < c - b) then b + j else negInputW N c)
    else if decide (a = 2) then (if decide (j = 0) then b + d else c + d)
    else (if decide (j = 0) then negInputW N (b + d) else negInputW N (c + d))
  hop_eq N a b c d := by
    by_cases h0 : a = 0
    · subst h0
      by_cases hb : b < N <;> simp [hb, Unbounded.ExtOp.toNat]
    by_cases h1 : a = 1
    · subst h1
      by_cases hbc : b < c <;> by_cases hc : c < N <;>
        by_cases hpar : (c - b) % 2 = 1 <;> simp [hbc, hc, hpar, Unbounded.ExtOp.toNat]
    by_cases h2 : a = 2
    · subst h2
      by_cases hb : b < N
      · by_cases hc : c < N
        · by_cases hbd : b + d < N
          · by_cases hcd : c + d < N <;> simp [hb, hc, hbd, hcd, Unbounded.ExtOp.toNat]
          · simp [hb, hc, hbd, Unbounded.ExtOp.toNat]
        · simp [hb, hc, Unbounded.ExtOp.toNat]
      · simp [hb, Unbounded.ExtOp.toNat]
    by_cases h3 : a = 3
    · subst h3
      by_cases hb : b < N
      · by_cases hc : c < N
        · by_cases hbd : b + d < N
          · by_cases hcd : c + d < N <;> simp [hb, hc, hbd, hcd, Unbounded.ExtOp.toNat]
          · simp [hb, hc, hbd, Unbounded.ExtOp.toNat]
        · simp [hb, hc, Unbounded.ExtOp.toNat]
      · simp [hb, Unbounded.ExtOp.toNat]
    simp [h0, h1, h2, h3, Unbounded.ExtOp.toNat]
  har_eq N a b c d := by
    by_cases h0 : a = 0
    · subst h0
      by_cases hb : b < N <;> simp [hb]
    by_cases h1 : a = 1
    · subst h1
      by_cases hbc : b < c <;> by_cases hc : c < N <;>
        by_cases hpar : (c - b) % 2 = 1 <;> simp [hbc, hc, hpar]
    by_cases h2 : a = 2
    · subst h2
      by_cases hb : b < N
      · by_cases hc : c < N
        · by_cases hbd : b + d < N
          · by_cases hcd : c + d < N <;> simp [hb, hc, hbd, hcd]
          · simp [hb, hc, hbd]
        · simp [hb, hc]
      · simp [hb]
    by_cases h3 : a = 3
    · subst h3
      by_cases hb : b < N
      · by_cases hc : c < N
        · by_cases hbd : b + d < N
          · by_cases hcd : c + d < N <;> simp [hb, hc, hbd, hcd]
          · simp [hb, hc, hbd]
        · simp [hb, hc]
      · simp [hb]
    simp [h0, h1, h2, h3]
  har_bound N a b c d := by apply extArity_le; split_ifs <;> omega
  hwires N a b c d j _ _ _ _ hj := by
    simp only [decide_eq_true_eq]
    split_ifs at hj
    all_goals
      replace hj := lt_extArity_elim hj
      dsimp only at hj
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  har := by space
  hwire := by space [negInputW, wire4, pack4, stride4]

private def layer2 : GateLayer 2 where
  op N a b c d :=
    if a = 0 ∧ b < N then .ac (.or b)
    else if a = 1 ∧ b < N ∧ c < N ∧ d < N then .ac (.or 2)
    else if a = 2 then .ac (.or N)
    else .ac (.or 0)
  opNum N a b c d :=
    if decide (a = 0) then (if decide (b < N) then 3 * b + 2 else 2)
    else if decide (a = 1) then
      (if decide (b < N) then (if decide (c < N) then
        (if decide (d < N) then 8 else 2) else 2) else 2)
    else if decide (a = 2) then 3 * N + 2 else 2
  arity N a b c d :=
    if decide (a = 0) then (if decide (b < N) then b else 0)
    else if decide (a = 1) then
      (if decide (b < N) then (if decide (c < N) then
        (if decide (d < N) then 2 else 0) else 0) else 0)
    else if decide (a = 2) then N else 0
  wire N a b c d j :=
    if decide (a = 0) then wire4 N 1 1 j b 0
    else if decide (a = 1) then (if decide (j = 0) then wire4 N 1 2 b c d else wire4 N 1 3 b c d)
    else (if decide (2 * j + 1 < N) then wire4 N 1 0 (2 * j) 0 0 else constFalseW N)
  hop_eq N a b c d := by
    by_cases h0 : a = 0
    · subst h0; by_cases hb : b < N <;> simp [hb, Unbounded.ExtOp.toNat]
    by_cases h1 : a = 1
    · subst h1; by_cases hb : b < N <;> by_cases hc : c < N <;> by_cases hd : d < N <;>
        simp [hb, hc, hd, Unbounded.ExtOp.toNat]
    by_cases h2 : a = 2
    · subst h2; simp [Unbounded.ExtOp.toNat]
    simp [h0, h1, h2, Unbounded.ExtOp.toNat]
  har_eq N a b c d := by
    by_cases h0 : a = 0
    · subst h0; by_cases hb : b < N <;> simp [hb]
    by_cases h1 : a = 1
    · subst h1; by_cases hb : b < N <;> by_cases hc : c < N <;> by_cases hd : d < N <;>
        simp [hb, hc, hd]
    by_cases h2 : a = 2
    · subst h2; simp
    simp [h0, h1, h2]
  har_bound N a b c d := by apply extArity_le; split_ifs <;> omega
  hwires N a b c d j _ _ _ _ hj := by
    simp only [decide_eq_true_eq]
    split_ifs at hj
    all_goals
      replace hj := lt_extArity_elim hj
      dsimp only at hj
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  har := by space
  hwire := by space [constFalseW, wire4, pack4, stride4]

private def layer3 : GateLayer 3 where
  op N a b c _ :=
    if a = 0 ∧ b < N then .ac .not
    else if a = 1 ∧ 1 ≤ b ∧ b < N then .ac (.or 2)
    else if a = 2 then .ac (.or (N - 1))
    else if a = 3 ∧ b ≤ N ∧ c ≤ N then .gate (2 * N)
    else .ac (.or 0)
  opNum N a b c _ :=
    if decide (a = 0) then (if decide (b < N) then 0 else 2)
    else if decide (a = 1) then (if decide (0 < b) then (if decide (b < N) then 8 else 2) else 2)
    else if decide (a = 2) then 3 * (N - 1) + 2
    else if decide (a = 3) then
      (if decide (b < N + 1) then (if decide (c < N + 1) then 3 * (2 * N) + 3 else 2) else 2)
    else 2
  arity N a b c _ :=
    if decide (a = 0) then (if decide (b < N) then 1 else 0)
    else if decide (a = 1) then (if decide (0 < b) then (if decide (b < N) then 2 else 0) else 0)
    else if decide (a = 2) then N - 1
    else if decide (a = 3) then
      (if decide (b < N + 1) then (if decide (c < N + 1) then 2 * N else 0) else 0)
    else 0
  wire N a b c _ j :=
    if decide (a = 0) then wire4 N 2 0 b 0 0
    else if decide (a = 1) then
      (if decide (j = 0) then wire4 N 1 0 (b - 1) 0 0 else wire4 N 2 0 (b - 1) 0 0)
    else if decide (a = 2) then wire4 N 2 0 j 0 0
    else (if decide (j < b) then wire4 N 2 0 j 0 0
          else if decide (j < b + (N - c)) then constTrueW N else constFalseW N)
  hop_eq N a b c _ := by
    by_cases h0 : a = 0
    · subst h0; by_cases hb : b < N <;> simp [hb, Unbounded.ExtOp.toNat]
    by_cases h1 : a = 1
    · subst h1; by_cases hb0 : 1 ≤ b <;> by_cases hbN : b < N <;>
        simp [hb0, hbN, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
    by_cases h2 : a = 2
    · subst h2; simp [Unbounded.ExtOp.toNat]
    by_cases h3 : a = 3
    · subst h3; by_cases hb : b ≤ N <;> by_cases hc : c ≤ N <;>
        simp [hb, hc, Unbounded.ExtOp.toNat]
    simp [h0, h1, h2, h3, Unbounded.ExtOp.toNat]
  har_eq N a b c _ := by
    by_cases h0 : a = 0
    · subst h0; by_cases hb : b < N <;> simp [hb]
    by_cases h1 : a = 1
    · subst h1; by_cases hb0 : 1 ≤ b <;> by_cases hbN : b < N <;>
        simp [hb0, hbN, show (0 < b) ↔ (1 ≤ b) by omega]
    by_cases h2 : a = 2
    · subst h2; simp
    by_cases h3 : a = 3
    · subst h3; by_cases hb : b ≤ N <;> by_cases hc : c ≤ N <;> simp [hb, hc]
    simp [h0, h1, h2, h3]
  har_bound N a b c _ := by apply extArity_le; split_ifs <;> omega
  hwires N a b c _ j _ _ _ _ hj := by
    simp only [decide_eq_true_eq]
    split_ifs at hj
    all_goals
      replace hj := lt_extArity_elim hj
      dsimp only at hj
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  har := by space
  hwire := by space [constTrueW, constFalseW, wire4, pack4, stride4]

private def layer4 : GateLayer 4 where
  op N a b c _ :=
    if a = 0 ∧ 1 ≤ b ∧ b < c ∧ c < N then .ac (.and (c - b + 2))
    else if a = 1 ∧ b ≤ N ∧ c ≤ N then .ac .not
    else if a = 2 ∧ 1 ≤ b ∧ b + 4 ≤ c ∧ c < N ∧ (c - b) % 2 = 0 then .ac (.and 2)
    else .ac (.or 0)
  opNum N a b c _ :=
    if decide (a = 0) then
      (if decide (0 < b) then (if decide (b < c) then
        (if decide (c < N) then 3 * (c - b + 2) + 1 else 2) else 2) else 2)
    else if decide (a = 1) then
      (if decide (b < N + 1) then (if decide (c < N + 1) then 0 else 2) else 2)
    else if decide (a = 2) then
      (if decide (0 < b) then (if decide (b + 3 < c) then
        (if decide (c < N) then (if decide ((c - b) % 2 = 0) then 7 else 2) else 2) else 2) else 2)
    else 2
  arity N a b c _ :=
    if decide (a = 0) then
      (if decide (0 < b) then (if decide (b < c) then
        (if decide (c < N) then c - b + 2 else 0) else 0) else 0)
    else if decide (a = 1) then
      (if decide (b < N + 1) then (if decide (c < N + 1) then 1 else 0) else 0)
    else if decide (a = 2) then
      (if decide (0 < b) then (if decide (b + 3 < c) then
        (if decide (c < N) then (if decide ((c - b) % 2 = 0) then 2 else 0) else 0) else 0) else 0)
    else 0
  wire N a b c _ j :=
    if decide (a = 0) then
      (if decide (j = 0) then wire4 N 3 1 b 0 0
       else if decide (j = 1) then wire4 N 2 0 c 0 0
       else wire4 N 3 0 (b + (j - 2)) 0 0)
    else if decide (a = 1) then wire4 N 3 3 b c 0
    else (if decide (j = 0) then negInputW N (b + 1) else c - 1)
  hop_eq N a b c _ := by
    by_cases h0 : a = 0
    · subst h0; by_cases hb0 : 1 ≤ b <;> by_cases hbc : b < c <;> by_cases hc : c < N <;>
        simp [hb0, hbc, hc, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
    by_cases h1 : a = 1
    · subst h1; by_cases hb : b ≤ N <;> by_cases hc : c ≤ N <;>
        simp [hb, hc, Unbounded.ExtOp.toNat]
    by_cases h2 : a = 2
    · subst h2; by_cases hb0 : 1 ≤ b <;> by_cases hbc4 : b + 4 ≤ c <;>
        by_cases hc : c < N <;> by_cases hpar : (c - b) % 2 = 0 <;>
        simp [hb0, hbc4, hc, hpar, show (0 < b) ↔ (1 ≤ b) by omega,
          show (b + 3 < c) ↔ (b + 4 ≤ c) by omega, Unbounded.ExtOp.toNat]
    simp [h0, h1, h2, Unbounded.ExtOp.toNat]
  har_eq N a b c _ := by
    by_cases h0 : a = 0
    · subst h0; by_cases hb0 : 1 ≤ b <;> by_cases hbc : b < c <;> by_cases hc : c < N <;>
        simp [hb0, hbc, hc, show (0 < b) ↔ (1 ≤ b) by omega]
    by_cases h1 : a = 1
    · subst h1; by_cases hb : b ≤ N <;> by_cases hc : c ≤ N <;> simp [hb, hc]
    by_cases h2 : a = 2
    · subst h2; by_cases hb0 : 1 ≤ b <;> by_cases hbc4 : b + 4 ≤ c <;>
        by_cases hc : c < N <;> by_cases hpar : (c - b) % 2 = 0 <;>
        simp [hb0, hbc4, hc, hpar, show (0 < b) ↔ (1 ≤ b) by omega,
          show (b + 3 < c) ↔ (b + 4 ≤ c) by omega]
    simp [h0, h1, h2]
  har_bound N a b c _ := by apply extArity_le; split_ifs <;> omega
  hwires N a b c _ j _ _ _ _ hj := by
    simp only [decide_eq_true_eq]
    split_ifs at hj
    all_goals
      replace hj := lt_extArity_elim hj
      dsimp only at hj
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  har := by space
  hwire := by space [negInputW, wire4, pack4, stride4]

private def layer5 : GateLayer 5 where
  op N a b c d :=
    if a < N ∧ 1 ≤ b ∧ b < c ∧ c < N ∧ 3 ≤ d ∧ d < c - b ∧ d % 2 = 1 ∧ a + (c - b) < N then
      .ac (.and ((c - b - d) + 2))
    else .ac (.or 0)
  opNum N a b c d :=
    if decide (a < N) then (if decide (0 < b) then (if decide (b < c) then (if decide (c < N) then
      (if decide (2 < d) then (if decide (d < c - b) then (if decide (d % 2 = 1) then
        (if decide (a + (c - b) < N) then 3 * ((c - b - d) + 2) + 1 else 2)
      else 2) else 2) else 2) else 2) else 2) else 2) else 2
  arity N a b c d :=
    if decide (a < N) then (if decide (0 < b) then (if decide (b < c) then (if decide (c < N) then
      (if decide (2 < d) then (if decide (d < c - b) then (if decide (d % 2 = 1) then
        (if decide (a + (c - b) < N) then (c - b - d) + 2 else 0)
      else 0) else 0) else 0) else 0) else 0) else 0) else 0
  wire N a b c d j :=
    if decide (j = 0) then negInputW N (a + d)
    else if decide (j = 1) then b + d
    else if decide (d + (j - 1) < c - b) then
      (if decide ((d + (j - 1)) % 2 = 1) then wire4 N 2 1 a b (d + (j - 1)) else constTrueW N)
    else constTrueW N
  hop_eq N a b c d := by
    by_cases ha : a < N
    · by_cases hb : 1 ≤ b
      · by_cases hbc : b < c
        · by_cases hc : c < N
          · by_cases hd3 : 3 ≤ d
            · by_cases hdc : d < c - b
              · by_cases hpar : d % 2 = 1
                · by_cases hac : a + (c - b) < N <;>
                    simp [ha, hb, hbc, hc, hd3, hdc, hpar, hac,
                      show (0 < b) ↔ (1 ≤ b) by omega, show (2 < d) ↔ (3 ≤ d) by omega,
                      Unbounded.ExtOp.toNat]
                · simp [ha, hb, hbc, hc, hd3, hdc, hpar, show (0 < b) ↔ (1 ≤ b) by omega,
                    show (2 < d) ↔ (3 ≤ d) by omega, Unbounded.ExtOp.toNat]
              · simp [ha, hb, hbc, hc, hd3, hdc, show (0 < b) ↔ (1 ≤ b) by omega,
                  show (2 < d) ↔ (3 ≤ d) by omega, Unbounded.ExtOp.toNat]
            · simp [ha, hb, hbc, hc, hd3, show (0 < b) ↔ (1 ≤ b) by omega,
                show (2 < d) ↔ (3 ≤ d) by omega, Unbounded.ExtOp.toNat]
          · simp [ha, hb, hbc, hc, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
        · simp [ha, hb, hbc, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
      · simp [ha, hb, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
    · simp [ha, Unbounded.ExtOp.toNat]
  har_eq N a b c d := by
    by_cases ha : a < N
    · by_cases hb : 1 ≤ b
      · by_cases hbc : b < c
        · by_cases hc : c < N
          · by_cases hd3 : 3 ≤ d
            · by_cases hdc : d < c - b
              · by_cases hpar : d % 2 = 1
                · by_cases hac : a + (c - b) < N <;>
                    simp [ha, hb, hbc, hc, hd3, hdc, hpar, hac,
                      show (0 < b) ↔ (1 ≤ b) by omega, show (2 < d) ↔ (3 ≤ d) by omega]
                · simp [ha, hb, hbc, hc, hd3, hdc, hpar, show (0 < b) ↔ (1 ≤ b) by omega,
                    show (2 < d) ↔ (3 ≤ d) by omega]
              · simp [ha, hb, hbc, hc, hd3, hdc, show (0 < b) ↔ (1 ≤ b) by omega,
                  show (2 < d) ↔ (3 ≤ d) by omega]
            · simp [ha, hb, hbc, hc, hd3, show (0 < b) ↔ (1 ≤ b) by omega,
                show (2 < d) ↔ (3 ≤ d) by omega]
          · simp [ha, hb, hbc, hc, show (0 < b) ↔ (1 ≤ b) by omega]
        · simp [ha, hb, hbc, show (0 < b) ↔ (1 ≤ b) by omega]
      · simp [ha, hb, show (0 < b) ↔ (1 ≤ b) by omega]
    · simp [ha]
  har_bound N a b c d := by apply extArity_le; split_ifs <;> omega
  hwires N a b c d j _ _ _ _ hj := by
    simp only [decide_eq_true_eq]
    split_ifs at hj
    all_goals
      replace hj := lt_extArity_elim hj
      dsimp only at hj
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  har := by space
  hwire := by space [negInputW, constTrueW, wire4, pack4, stride4]

private def layer6 : GateLayer 6 where
  op N a b c d :=
    if a = 0 ∧ b < N ∧ 1 ≤ c ∧ c < d ∧ d < N ∧ b ≠ c ∧ b + (d - c) < N then .ac (.or (d - c))
    else if (a = 1 ∨ a = 2) ∧ 1 ≤ b ∧ b < c ∧ c < N then .ac .not
    else if a = 3 ∧ b < N then .ac (.or N)
    else .ac (.or 0)
  opNum N a b c d :=
    if decide (a = 0) then
      (if decide (b < N) then (if decide (0 < c) then (if decide (c < d) then
        (if decide (d < N) then
          (if decide (b = c) then 2
           else if decide (b + (d - c) < N) then 3 * (d - c) + 2 else 2)
        else 2) else 2) else 2) else 2)
    else if decide (a = 1) then
      (if decide (0 < b) then
        (if decide (b < c) then (if decide (c < N) then 0 else 2) else 2)
      else 2)
    else if decide (a = 2) then
      (if decide (0 < b) then
        (if decide (b < c) then (if decide (c < N) then 0 else 2) else 2)
      else 2)
    else if decide (a = 3) then (if decide (b < N) then 3 * N + 2 else 2)
    else 2
  arity N a b c d :=
    if decide (a = 0) then
      (if decide (b < N) then (if decide (0 < c) then (if decide (c < d) then
        (if decide (d < N) then
          (if decide (b = c) then 0 else if decide (b + (d - c) < N) then d - c else 0)
        else 0) else 0) else 0) else 0)
    else if decide (a = 1) then
      (if decide (0 < b) then
        (if decide (b < c) then (if decide (c < N) then 1 else 0) else 0)
      else 0)
    else if decide (a = 2) then
      (if decide (0 < b) then
        (if decide (b < c) then (if decide (c < N) then 1 else 0) else 0)
      else 0)
    else if decide (a = 3) then (if decide (b < N) then N else 0)
    else 0
  wire N a b c d j :=
    if decide (a = 0) then
      (if decide (2 < j) then (if decide (j % 2 = 1) then wire4 N 5 b c d j else constFalseW N)
       else constFalseW N)
    else if decide (a = 1) then wire4 N 4 0 b c 0
    else if decide (a = 2) then wire4 N 4 2 b c 0
    else (if decide (0 < j) then (if decide (j + b < N) then wire4 N 4 0 j (j + b) 0
          else constFalseW N) else constFalseW N)
  hop_eq N a b c d := by
    by_cases h0 : a = 0
    · subst h0
      by_cases hb : b < N
      · by_cases hc0 : 1 ≤ c
        · by_cases hcd : c < d
          · by_cases hd : d < N
            · by_cases hbc : b = c
              · simp [hc0, hcd, hd, hbc, show (0 < c) ↔ (1 ≤ c) by omega,
                  Unbounded.ExtOp.toNat]
              · by_cases hbd : b + (d - c) < N <;>
                  simp [hb, hc0, hcd, hd, hbc, hbd, show (0 < c) ↔ (1 ≤ c) by omega,
                    Unbounded.ExtOp.toNat]
            · simp [hb, hc0, hcd, hd, show (0 < c) ↔ (1 ≤ c) by omega, Unbounded.ExtOp.toNat]
          · simp [hb, hc0, hcd, show (0 < c) ↔ (1 ≤ c) by omega, Unbounded.ExtOp.toNat]
        · simp [hb, hc0, show (0 < c) ↔ (1 ≤ c) by omega, Unbounded.ExtOp.toNat]
      · simp [hb, Unbounded.ExtOp.toNat]
    by_cases h1 : a = 1
    · subst h1; by_cases hb0 : 1 ≤ b <;> by_cases hbc : b < c <;> by_cases hcN : c < N <;>
        simp [hb0, hbc, hcN, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
    by_cases h2 : a = 2
    · subst h2; by_cases hb0 : 1 ≤ b <;> by_cases hbc : b < c <;> by_cases hcN : c < N <;>
        simp [hb0, hbc, hcN, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
    by_cases h3 : a = 3
    · subst h3; by_cases hbN : b < N <;> simp [hbN, Unbounded.ExtOp.toNat]
    simp [h0, h1, h2, h3, Unbounded.ExtOp.toNat]
  har_eq N a b c d := by
    by_cases h0 : a = 0
    · subst h0
      by_cases hb : b < N
      · by_cases hc0 : 1 ≤ c
        · by_cases hcd : c < d
          · by_cases hd : d < N
            · by_cases hbc : b = c
              · simp [hc0, hcd, hd, hbc, show (0 < c) ↔ (1 ≤ c) by omega]
              · by_cases hbd : b + (d - c) < N <;>
                  simp [hb, hc0, hcd, hd, hbc, hbd, show (0 < c) ↔ (1 ≤ c) by omega]
            · simp [hb, hc0, hcd, hd, show (0 < c) ↔ (1 ≤ c) by omega]
          · simp [hb, hc0, hcd, show (0 < c) ↔ (1 ≤ c) by omega]
        · simp [hb, hc0, show (0 < c) ↔ (1 ≤ c) by omega]
      · simp [hb]
    by_cases h1 : a = 1
    · subst h1; by_cases hb0 : 1 ≤ b <;> by_cases hbc : b < c <;> by_cases hcN : c < N <;>
        simp [hb0, hbc, hcN, show (0 < b) ↔ (1 ≤ b) by omega]
    by_cases h2 : a = 2
    · subst h2; by_cases hb0 : 1 ≤ b <;> by_cases hbc : b < c <;> by_cases hcN : c < N <;>
        simp [hb0, hbc, hcN, show (0 < b) ↔ (1 ≤ b) by omega]
    by_cases h3 : a = 3
    · subst h3; by_cases hbN : b < N <;> simp [hbN]
    simp [h0, h1, h2, h3]
  har_bound N a b c d := by apply extArity_le; split_ifs <;> omega
  hwires N a b c d j _ _ _ _ hj := by
    simp only [decide_eq_true_eq]
    split_ifs at hj
    all_goals
      replace hj := lt_extArity_elim hj
      dsimp only at hj
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  har := by space
  hwire := by space [constFalseW, wire4, pack4, stride4]

private def layer7 : GateLayer 7 where
  op N a b c d :=
    if a = 0 ∧ 1 ≤ b ∧ b ≤ c ∧ c < N then .ac (.and 2)
    else if a = 1 ∧ b ≤ N then .ac (.or N)
    else if a = 2 ∧ b < N ∧ 1 ≤ c ∧ c < d ∧ d < N then .ac (.or 2)
    else if a = 3 ∧ b ≤ N ∧ c < N then .ac (.and 2)
    else .ac (.or 0)
  opNum N a b c d :=
    if decide (a = 0) then
      (if decide (0 < b) then
        (if decide (b < c + 1) then (if decide (c < N) then 7 else 2) else 2)
      else 2)
    else if decide (a = 1) then (if decide (b < N + 1) then 3 * N + 2 else 2)
    else if decide (a = 2) then
      (if decide (b < N) then (if decide (0 < c) then (if decide (c < d) then
        (if decide (d < N) then 8 else 2) else 2) else 2) else 2)
    else if decide (a = 3) then
      (if decide (b < N + 1) then (if decide (c < N) then 7 else 2) else 2)
    else 2
  arity N a b c d :=
    if decide (a = 0) then
      (if decide (0 < b) then
        (if decide (b < c + 1) then (if decide (c < N) then 2 else 0) else 0)
      else 0)
    else if decide (a = 1) then (if decide (b < N + 1) then N else 0)
    else if decide (a = 2) then
      (if decide (b < N) then (if decide (0 < c) then (if decide (c < d) then
        (if decide (d < N) then 2 else 0) else 0) else 0) else 0)
    else if decide (a = 3) then
      (if decide (b < N + 1) then (if decide (c < N) then 2 else 0) else 0)
    else 0
  wire N a b c d j :=
    if decide (a = 0) then
      (if decide (b < c) then (if decide (j = 0) then wire4 N 4 0 b c 0 else wire4 N 6 2 b c 0)
       else if decide (j = 0) then wire4 N 3 1 b 0 0 else wire4 N 2 0 b 0 0)
    else if decide (a = 1) then
      (if decide (b < j + 1) then wire4 N 6 3 j 0 0 else constFalseW N)
    else if decide (a = 2) then
      (if decide (b = c) then constTrueW N
       else if decide (b = 0) then constTrueW N
       else if decide (j = 0) then
         (if decide (b + (d - c) < N) then wire4 N 6 1 b (b + (d - c)) 0 else constTrueW N)
       else (if decide (b + (d - c) < N) then wire4 N 6 0 b c d else constFalseW N))
    else (if decide (j = 0) then wire4 N 3 3 b c 0 else wire4 N 4 1 b (c + 1) 0)
  hop_eq N a b c d := by
    by_cases h0 : a = 0
    · subst h0; by_cases hb0 : 1 ≤ b <;> by_cases hbc : b ≤ c <;> by_cases hcN : c < N <;>
        simp [hb0, hbc, hcN, show (0 < b) ↔ (1 ≤ b) by omega,
          show (b < c + 1) ↔ (b ≤ c) by omega, Unbounded.ExtOp.toNat]
    by_cases h1 : a = 1
    · subst h1; by_cases hbLe : b ≤ N <;> simp [hbLe, Unbounded.ExtOp.toNat]
    by_cases h2 : a = 2
    · subst h2; by_cases hbN : b < N <;> by_cases hc0 : 1 ≤ c <;> by_cases hcd : c < d <;>
        by_cases hdN : d < N <;>
        simp [hbN, hc0, hcd, hdN, show (0 < c) ↔ (1 ≤ c) by omega, Unbounded.ExtOp.toNat]
    by_cases h3 : a = 3
    · subst h3; by_cases hbLe : b ≤ N <;> by_cases hcN : c < N <;>
        simp [hbLe, hcN, Unbounded.ExtOp.toNat]
    simp [h0, h1, h2, h3, Unbounded.ExtOp.toNat]
  har_eq N a b c d := by
    by_cases h0 : a = 0
    · subst h0; by_cases hb0 : 1 ≤ b <;> by_cases hbc : b ≤ c <;> by_cases hcN : c < N <;>
        simp [hb0, hbc, hcN, show (0 < b) ↔ (1 ≤ b) by omega,
          show (b < c + 1) ↔ (b ≤ c) by omega]
    by_cases h1 : a = 1
    · subst h1; by_cases hbLe : b ≤ N <;> simp [hbLe]
    by_cases h2 : a = 2
    · subst h2; by_cases hbN : b < N <;> by_cases hc0 : 1 ≤ c <;> by_cases hcd : c < d <;>
        by_cases hdN : d < N <;> simp [hbN, hc0, hcd, hdN, show (0 < c) ↔ (1 ≤ c) by omega]
    by_cases h3 : a = 3
    · subst h3; by_cases hbLe : b ≤ N <;> by_cases hcN : c < N <;>
        simp [hbLe, hcN]
    simp [h0, h1, h2, h3]
  har_bound N a b c d := by apply extArity_le; split_ifs <;> omega
  hwires N a b c d j _ _ _ _ hj := by
    by_cases h0 : a = 0
    · subst h0
      rw [ite_eq_left (by decide)]
      simp only [show (0 = 1) ↔ False by decide, show (0 = 2) ↔ False by decide,
        show (0 = 3) ↔ False by decide, true_and, false_and, ↓reduceIte] at hj
      split_ifs at hj <;> replace hj := lt_extArity_elim hj <;> dsimp only at hj
      · split_ifs <;> apply hwires_wire4 <;> omega
      · exfalso
        omega
    by_cases h1 : a = 1
    · subst h1
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      simp only [show (1 = 0) ↔ False by decide, show (1 = 2) ↔ False by decide,
        show (1 = 3) ↔ False by decide, true_and, false_and, ↓reduceIte] at hj
      split_ifs at hj <;> replace hj := lt_extArity_elim hj <;> dsimp only at hj
      · simp only [constFalseW]
        split_ifs <;> apply hwires_wire4 <;> omega
      · exfalso
        omega
    by_cases h2 : a = 2
    · subst h2
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
      simp only [show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide,
        show (2 = 3) ↔ False by decide, true_and, false_and, ↓reduceIte] at hj
      split_ifs at hj <;> replace hj := lt_extArity_elim hj <;> dsimp only at hj
      · simp only [constTrueW, constFalseW, decide_eq_true_eq]
        split_ifs <;> apply hwires_wire4 <;> omega
      · exfalso
        omega
    by_cases h3 : a = 3
    · subst h3
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      simp only [show (3 = 0) ↔ False by decide, show (3 = 1) ↔ False by decide,
        show (3 = 2) ↔ False by decide, true_and, false_and, ↓reduceIte] at hj
      split_ifs at hj <;> replace hj := lt_extArity_elim hj <;> dsimp only at hj
      · split_ifs <;> apply hwires_wire4 <;> omega
      · exfalso
        omega
    simp only [h0, h1, h2, h3, false_and, ↓reduceIte] at hj
    replace hj := lt_extArity_elim hj
    dsimp only at hj
    exfalso
    omega
  hop := by space
  har := by space
  hwire := by space [constTrueW, constFalseW, wire4, pack4, stride4]

private theorem natSize_inSpace :
    ComputableInSpace Nat.size encNat encNat (fun n => (encNat n).length) := by
  have hlog : ComputableInLogSpace Nat.size encNat encNat :=
    (computableInLogSpace_bitsLength.comp
      (ComputableInLogSpace.of_eq (f := Nat.bits) (encIn := encNat) (encMid := encBits)
        fun _ => rfl)).congr_fun fun n => (Nat.size_eq_bits_len n).symm
  exact (hlog.inSpace_of_length_log ⟨1, fun n => by
    rw [one_mul]
    simpa only [encNat_apply, Nat.size_eq_bits_len] using
      length_encNat_le_log2 (le_refl (encNat n).length)⟩).mono_le fun _ => Nat.log2_le_self _

private theorem div2_iterate_eq (m k : ℕ) : (fun q : ℕ => q / 2)^[k] m = m / 2 ^ k := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Nat.div_div_eq_div_mul, ← Nat.pow_succ]

private theorem natTestBit_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ => p.1.testBit p.2) (encProd encNat encNat) encBool
      (fun p => (encProd encNat encNat p).length) := by
  have hsz : ComputableInSpace (fun p : ℕ × ℕ => p.1.size) (encProd encNat encNat) encNat
      (fun p => (encProd encNat encNat p).length) :=
    ComputableInSpace.budget_comp_linear natSize_inSpace (by space)
  have hiter : ComputableInSpace (fun p : ℕ × ℕ => (fun q : ℕ => q / 2)^[min p.2 p.1.size] p.1)
      (encProd encNat encNat) encNat (fun p => (encProd encNat encNat p).length) :=
    ComputableInSpace.budget_iterate (by space) (by space) (by space)
      (fun p k _ => by
        rw [div2_iterate_eq, encNat_apply, Nat.size_eq_bits_len]
        calc (p.1 / 2 ^ k).size ≤ p.1.size := Nat.size_le_size (Nat.div_le_self _ _)
          _ ≤ (encProd encNat encNat p).length := by
            simp [encProd_apply, length_delimit, encNat_apply, Nat.size_eq_bits_len]; omega)
      (BigOLe.refl _)
  have hres := ComputableInSpace.budget_natEq
    (ComputableInSpace.budget_natMod hiter (ComputableInSpace.budget_const 2))
    (ComputableInSpace.budget_const 1)
  refine hres.of_enc_eq fun p => congrArg encBool ?_
  rw [div2_iterate_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hlt : p.2 < p.1.size
  · simp [Nat.min_eq_left hlt.le]
  · have hge : p.1.size ≤ p.2 := Nat.le_of_not_lt hlt
    have hpow : p.1 < 2 ^ p.2 :=
      (Nat.size_le.mp le_rfl).trans_le (Nat.pow_le_pow_right (by omega) hge)
    have hs : p.1 < 2 ^ p.1.size := Nat.size_le.mp le_rfl
    simp [Nat.min_eq_right hge, Nat.div_eq_of_lt hpow, Nat.div_eq_of_lt hs]

private def initBitAt (m k : ℕ) : Bool :=
  let off := k % (2 * m.size + 11)
  if decide (off = 2 * m.size + 10) then false
  else if decide (off % 2 = 0) then true
  else
    let u := off / 2
    if decide (u = 0) then true else if decide (u = 1) then false
    else if decide (u = 2) then true else if decide (u = 3) then true
    else if decide (u = 4) then false else m.testBit (u - 5)

private theorem initBitAt_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ => initBitAt p.1 p.2) (encProd encNat encNat) encBool
      (fun p => (encProd encNat encNat p).length) := by
  have hsz : ComputableInSpace (fun p : ℕ × ℕ => p.1.size) (encProd encNat encNat) encNat
      (fun p => (encProd encNat encNat p).length) :=
    ComputableInSpace.budget_comp_linear natSize_inSpace (by space)
  have htb := natTestBit_inSpace
  space [initBitAt]

private def layer8 (bound? : Option ℕ) : GateLayer 8 where
  op N a b c _ :=
    if a = 0 ∧ b < N then .ac (.or N)
    else if a = 1 ∧ b ≤ N then .ac .not
    else if a = 2 ∧ 1 ≤ b ∧ b < c ∧ c < N then .ac (.and N)
    else if a = 3 ∧ 1 ≤ b ∧ b < c ∧ c < N then
      match bound? with
      | some B => if c - b = 2 * (B.size + 1) then .ac (.and B.size) else .ac (.or 0)
      | none => .ac (.or 0)
    else .ac (.or 0)
  opNum N a b c _ :=
    if decide (a = 0) then (if decide (b < N) then 3 * N + 2 else 2)
    else if decide (a = 1) then (if decide (b < N + 1) then 0 else 2)
    else if decide (a = 2) then
      (if decide (0 < b) then (if decide (b < c) then (if decide (c < N) then 3 * N + 1 else 2)
        else 2) else 2)
    else if decide (a = 3) then
      match bound? with
      | some B =>
        if decide (0 < b) then (if decide (b < c) then (if decide (c < N) then
          (if decide (c - b = 2 * (B.size + 1)) then 3 * B.size + 1 else 2) else 2) else 2) else 2
      | none => 2
    else 2
  arity N a b c _ :=
    if decide (a = 0) then (if decide (b < N) then N else 0)
    else if decide (a = 1) then (if decide (b < N + 1) then 1 else 0)
    else if decide (a = 2) then
      (if decide (0 < b) then
        (if decide (b < c) then (if decide (c < N) then N else 0) else 0)
      else 0)
    else if decide (a = 3) then
      match bound? with
      | some B =>
        if decide (0 < b) then (if decide (b < c) then (if decide (c < N) then
          (if decide (c - b = 2 * (B.size + 1)) then B.size else 0) else 0) else 0) else 0
      | none => 0
    else 0
  wire N a b c _ j :=
    if decide (a = 0) then wire4 N 7 0 b j 0
    else if decide (a = 1) then wire4 N 7 1 b 0 0
    else if decide (a = 2) then wire4 N 7 2 j b c
    else match bound? with
      | some B =>
        if B.testBit j then b + 3 + 2 * j else negInputW N (b + 3 + 2 * j)
      | none => 0
  hop_eq N a b c _ := by
    by_cases h0 : a = 0
    · subst h0; by_cases hb : b < N <;> simp [hb, Unbounded.ExtOp.toNat]
    by_cases h1 : a = 1
    · subst h1; by_cases hb : b ≤ N <;> simp [hb, Unbounded.ExtOp.toNat]
    by_cases h2 : a = 2
    · subst h2; by_cases hb0 : 1 ≤ b <;> by_cases hbc : b < c <;> by_cases hcN : c < N <;>
        simp [hb0, hbc, hcN, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
    by_cases h3 : a = 3
    · subst h3
      cases bound? with
      | none => simp [Unbounded.ExtOp.toNat]
      | some B =>
        by_cases hb0 : 1 ≤ b <;> by_cases hbc : b < c <;> by_cases hcN : c < N <;>
          by_cases hlen : c - b = 2 * (B.size + 1) <;>
          simp [hb0, hbc, hcN, hlen, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
    simp [h0, h1, h2, h3, Unbounded.ExtOp.toNat]
  har_eq N a b c _ := by
    by_cases h0 : a = 0
    · subst h0; by_cases hb : b < N <;> simp [hb]
    by_cases h1 : a = 1
    · subst h1; by_cases hb : b ≤ N <;> simp [hb]
    by_cases h2 : a = 2
    · subst h2; by_cases hb0 : 1 ≤ b <;> by_cases hbc : b < c <;> by_cases hcN : c < N <;>
        simp [hb0, hbc, hcN, show (0 < b) ↔ (1 ≤ b) by omega]
    by_cases h3 : a = 3
    · subst h3
      cases bound? with
      | none => simp
      | some B =>
        by_cases hb0 : 1 ≤ b <;> by_cases hbc : b < c <;> by_cases hcN : c < N <;>
          by_cases hlen : c - b = 2 * (B.size + 1) <;>
          simp [hb0, hbc, hcN, hlen, show (0 < b) ↔ (1 ≤ b) by omega]
    simp [h0, h1, h2, h3]
  har_bound N a b c _ := by apply extArity_le; cases bound? <;> dsimp only <;> split_ifs <;> omega
  hwires N a b c _ j _ _ _ _ hj := by
    cases bound? <;> dsimp only at hj ⊢
    all_goals
      simp only [decide_eq_true_eq]
      split_ifs at hj
      all_goals
        replace hj := lt_extArity_elim hj
        dsimp only at hj
        first
        | (left; omega)
        | (split_ifs <;> first
            | (left; omega)
            | (apply hwires_wire4 <;> omega))
  hop := by cases bound? with
    | none => dsimp only; space
    | some _ => dsimp only; space
  har := by cases bound? with
    | none => dsimp only; space
    | some _ => dsimp only; space
  hwire := by cases bound? with
    | none => dsimp only; space [wire4, pack4, stride4]
    | some B =>
      have hB : ComputableInSpace (fun _ : U5 × ℕ => B)
          (encProd encU5 encNat) encNat (fun u => (encProd encU5 encNat u).length) :=
        ComputableInSpace.budget_const B
      have hpair : ComputableInSpace (fun u : U5 × ℕ => (B, u.2))
          (encProd encU5 encNat) (encProd encNat encNat)
          (fun u => (encProd encU5 encNat u).length) :=
        ComputableInSpace.budget_prod hB (ComputableInSpace.snd encU5 encNat)
      have htb : ComputableInSpace (fun u : U5 × ℕ => B.testBit u.2)
          (encProd encU5 encNat) encBool (fun u => (encProd encU5 encNat u).length) :=
        ComputableInSpace.budget_comp_linear (g := fun p : ℕ × ℕ => p.1.testBit p.2)
          natTestBit_inSpace hpair
      dsimp only; space [negInputW, wire4, pack4, stride4]

private def layer9 (bound? : Option ℕ) : GateLayer 9 where
  op N a b c d :=
    if a = 0 then .ac (.or N)
    else if a = 1 ∧ 1 ≤ b ∧ b < c ∧ c < N then .ac (.and 3)
    else if a = 2 ∧ 1 ≤ b ∧ b < c ∧ c < N then
      match bound? with
      | some B =>
        if c - b = 2 * (B.size + 1) ∧ d < B.size ∧ B.testBit d = true then
          .ac (.and (B.size - d))
        else .ac (.or 0)
      | none => .ac (.or 0)
    else .ac (.or 0)
  opNum N a b c d :=
    if decide (a = 0) then 3 * N + 2
    else if decide (a = 1) then
      (if decide (0 < b) then
        (if decide (b < c) then (if decide (c < N) then 10 else 2) else 2)
      else 2)
    else if decide (a = 2) then
      match bound? with
      | some B =>
        if decide (0 < b) then (if decide (b < c) then (if decide (c < N) then
          (if decide (c - b = 2 * (B.size + 1)) then (if decide (d < B.size) then
            (if B.testBit d then 3 * (B.size - d) + 1 else 2)
          else 2) else 2) else 2) else 2) else 2
      | none => 2
    else 2
  arity N a b c d :=
    if decide (a = 0) then N
    else if decide (a = 1) then
      (if decide (0 < b) then
        (if decide (b < c) then (if decide (c < N) then 3 else 0) else 0)
      else 0)
    else if decide (a = 2) then
      match bound? with
      | some B =>
        if decide (0 < b) then (if decide (b < c) then (if decide (c < N) then
          (if decide (c - b = 2 * (B.size + 1)) then (if decide (d < B.size) then
            (if B.testBit d then B.size - d else 0)
          else 0) else 0) else 0) else 0) else 0
      | none => 0
    else 0
  wire N a b c d j :=
    if decide (a = 0) then wire4 N 8 0 j 0 0
    else if decide (a = 1) then
      (if decide (j = 0) then wire4 N 4 0 b c 0
       else if decide (j = 1) then wire4 N 8 1 (c - b + 1) 0 0 else wire4 N 8 2 b c 0)
    else match bound? with
      | some B =>
        if decide (j = 0) then negInputW N (b + 3 + 2 * d)
        else if B.testBit (d + j) then b + 3 + 2 * (d + j)
        else negInputW N (b + 3 + 2 * (d + j))
      | none => 0
  hop_eq N a b c d := by
    by_cases h0 : a = 0
    · subst h0; simp [Unbounded.ExtOp.toNat]
    by_cases h1 : a = 1
    · subst h1; by_cases hb0 : 1 ≤ b <;> by_cases hbc : b < c <;> by_cases hcN : c < N <;>
        simp [hb0, hbc, hcN, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
    by_cases h2 : a = 2
    · subst h2
      cases bound? with
      | none => simp [Unbounded.ExtOp.toNat]
      | some B =>
        by_cases hb0 : 1 ≤ b
        · by_cases hbc : b < c
          · by_cases hcN : c < N
            · by_cases hlen : c - b = 2 * (B.size + 1)
              · by_cases hd : d < B.size
                · by_cases hbit : B.testBit d = true <;>
                    simp [hb0, hbc, hcN, hlen, hd, hbit, show (0 < b) ↔ (1 ≤ b) by omega,
                      Unbounded.ExtOp.toNat]
                · simp [hb0, hbc, hcN, hlen, hd, show (0 < b) ↔ (1 ≤ b) by omega,
                    Unbounded.ExtOp.toNat]
              · simp [hb0, hbc, hcN, hlen, show (0 < b) ↔ (1 ≤ b) by omega,
                  Unbounded.ExtOp.toNat]
            · simp [hb0, hbc, hcN, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
          · simp [hb0, hbc, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
        · simp [hb0, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
    simp [h0, h1, h2, Unbounded.ExtOp.toNat]
  har_eq N a b c d := by
    by_cases h0 : a = 0
    · subst h0; simp
    by_cases h1 : a = 1
    · subst h1; by_cases hb0 : 1 ≤ b <;> by_cases hbc : b < c <;> by_cases hcN : c < N <;>
        simp [hb0, hbc, hcN, show (0 < b) ↔ (1 ≤ b) by omega]
    by_cases h2 : a = 2
    · subst h2
      cases bound? with
      | none => simp
      | some B =>
        by_cases hb0 : 1 ≤ b
        · by_cases hbc : b < c
          · by_cases hcN : c < N
            · by_cases hlen : c - b = 2 * (B.size + 1)
              · by_cases hd : d < B.size
                · by_cases hbit : B.testBit d = true <;>
                    simp [hb0, hbc, hcN, hlen, hd, hbit, show (0 < b) ↔ (1 ≤ b) by omega]
                · simp [hb0, hbc, hcN, hlen, hd, show (0 < b) ↔ (1 ≤ b) by omega]
              · simp [hb0, hbc, hcN, hlen, show (0 < b) ↔ (1 ≤ b) by omega]
            · simp [hb0, hbc, hcN, show (0 < b) ↔ (1 ≤ b) by omega]
          · simp [hb0, hbc, show (0 < b) ↔ (1 ≤ b) by omega]
        · simp [hb0, show (0 < b) ↔ (1 ≤ b) by omega]
    simp [h0, h1, h2]
  har_bound N a b c d := by apply extArity_le; cases bound? <;> dsimp only <;> split_ifs <;> omega
  hwires N a b c d j _ _ _ _ hj := by
    cases bound? <;> dsimp only at hj ⊢
    all_goals
      simp only [decide_eq_true_eq]
      split_ifs at hj
      all_goals
        replace hj := lt_extArity_elim hj
        dsimp only at hj
        first
        | (left; omega)
        | (split_ifs <;> first
            | (left; omega)
            | (apply hwires_wire4 <;> omega))
  hop := by cases bound? with
    | none => dsimp only; space
    | some B =>
      have hB : ComputableInSpace (fun _ : U5 => B)
          encU5 encNat (fun u => (encU5 u).length) :=
        ComputableInSpace.budget_const B
      have hpair : ComputableInSpace (fun u : U5 => (B, u.2.2))
          encU5 (encProd encNat encNat) (fun u => (encU5 u).length) :=
        ComputableInSpace.budget_prod hB (by space)
      have htb : ComputableInSpace (fun u : U5 => B.testBit u.2.2)
          encU5 encBool (fun u => (encU5 u).length) :=
        ComputableInSpace.budget_comp_linear (g := fun p : ℕ × ℕ => p.1.testBit p.2)
          natTestBit_inSpace hpair
      dsimp only; space
  har := by cases bound? with
    | none => dsimp only; space
    | some B =>
      have hB : ComputableInSpace (fun _ : U5 => B)
          encU5 encNat (fun u => (encU5 u).length) :=
        ComputableInSpace.budget_const B
      have hpair : ComputableInSpace (fun u : U5 => (B, u.2.2))
          encU5 (encProd encNat encNat) (fun u => (encU5 u).length) :=
        ComputableInSpace.budget_prod hB (by space)
      have htb : ComputableInSpace (fun u : U5 => B.testBit u.2.2)
          encU5 encBool (fun u => (encU5 u).length) :=
        ComputableInSpace.budget_comp_linear (g := fun p : ℕ × ℕ => p.1.testBit p.2)
          natTestBit_inSpace hpair
      dsimp only; space
  hwire := by cases bound? with
    | none => dsimp only; space [wire4, pack4, stride4]
    | some B =>
      have hB : ComputableInSpace (fun _ : U5 × ℕ => B)
          (encProd encU5 encNat) encNat (fun u => (encProd encU5 encNat u).length) :=
        ComputableInSpace.budget_const B
      have hpair : ComputableInSpace (fun u : U5 × ℕ => (B, u.1.2.2 + u.2))
          (encProd encU5 encNat) (encProd encNat encNat)
          (fun u => (encProd encU5 encNat u).length) :=
        ComputableInSpace.budget_prod hB (by space)
      have htb : ComputableInSpace (fun u : U5 × ℕ => B.testBit (u.1.2.2 + u.2))
          (encProd encU5 encNat) encBool (fun u => (encProd encU5 encNat u).length) :=
        ComputableInSpace.budget_comp_linear (g := fun p : ℕ × ℕ => p.1.testBit p.2)
          natTestBit_inSpace hpair
      dsimp only; space [negInputW, wire4, pack4, stride4]

private def layer10 (bound? : Option ℕ) : GateLayer 10 where
  op N a b c _ :=
    if a = 0 then .ac .not
    else if a = 1 ∧ 1 ≤ b ∧ b < N then .ac (.or N)
    else if a = 2 ∧ b < N then .ac (.or N)
    else if a = 3 ∧ 1 ≤ b ∧ b < c ∧ c < N then
      match bound? with
      | some B =>
        if c - b < 2 * (B.size + 1) then .ac (.and 0)
        else if c - b = 2 * (B.size + 1) then .ac (.or (B.size + 1))
        else .ac (.or 0)
      | none => .ac (.or 0)
    else .ac (.or 0)
  opNum N a b c _ :=
    if decide (a = 0) then 0
    else if decide (a = 1) then
      (if decide (0 < b) then (if decide (b < N) then 3 * N + 2 else 2) else 2)
    else if decide (a = 2) then (if decide (b < N) then 3 * N + 2 else 2)
    else if decide (a = 3) then
      match bound? with
      | some B =>
        if decide (0 < b) then (if decide (b < c) then (if decide (c < N) then
          (if decide (c - b < 2 * (B.size + 1)) then 1
           else if decide (c - b = 2 * (B.size + 1)) then 3 * (B.size + 1) + 2 else 2)
        else 2) else 2) else 2
      | none => 2
    else 2
  arity N a b c _ :=
    if decide (a = 0) then 1
    else if decide (a = 1) then (if decide (0 < b) then (if decide (b < N) then N else 0) else 0)
    else if decide (a = 2) then (if decide (b < N) then N else 0)
    else if decide (a = 3) then
      match bound? with
      | some B =>
        if decide (0 < b) then (if decide (b < c) then (if decide (c < N) then
          (if decide (c - b < 2 * (B.size + 1)) then 0
           else if decide (c - b = 2 * (B.size + 1)) then B.size + 1 else 0)
        else 0) else 0) else 0
      | none => 0
    else 0
  wire N a b c _ j :=
    if decide (a = 0) then wire4 N 9 0 0 0 0
    else if decide (a = 1) then wire4 N 9 1 b j 0
    else if decide (a = 2) then wire4 N 9 1 j b 0
    else match bound? with
      | some B => if decide (j = B.size) then wire4 N 8 3 b c 0 else wire4 N 9 2 b c j
      | none => 0
  hop_eq N a b c _ := by
    by_cases h0 : a = 0
    · subst h0; simp [Unbounded.ExtOp.toNat]
    by_cases h1 : a = 1
    · subst h1; by_cases hb0 : 1 ≤ b <;> by_cases hbN : b < N <;>
        simp [hb0, hbN, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
    by_cases h2 : a = 2
    · subst h2; by_cases hbN : b < N <;> simp [hbN, Unbounded.ExtOp.toNat]
    by_cases h3 : a = 3
    · subst h3
      cases bound? with
      | none => simp [Unbounded.ExtOp.toNat]
      | some B =>
        by_cases hb0 : 1 ≤ b
        · by_cases hbc : b < c
          · by_cases hcN : c < N
            · by_cases hlt : c - b < 2 * (B.size + 1)
              · simp [hb0, hbc, hcN, hlt, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
              · by_cases heq : c - b = 2 * (B.size + 1) <;>
                  simp [hb0, hbc, hcN, hlt, heq, show (0 < b) ↔ (1 ≤ b) by omega,
                    Unbounded.ExtOp.toNat]
            · simp [hb0, hbc, hcN, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
          · simp [hb0, hbc, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
        · simp [hb0, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
    simp [h0, h1, h2, h3, Unbounded.ExtOp.toNat]
  har_eq N a b c _ := by
    by_cases h0 : a = 0
    · subst h0; simp
    by_cases h1 : a = 1
    · subst h1; by_cases hb0 : 1 ≤ b <;> by_cases hbN : b < N <;>
        simp [hb0, hbN, show (0 < b) ↔ (1 ≤ b) by omega]
    by_cases h2 : a = 2
    · subst h2; by_cases hbN : b < N <;> simp [hbN]
    by_cases h3 : a = 3
    · subst h3
      cases bound? with
      | none => simp
      | some B =>
        by_cases hb0 : 1 ≤ b
        · by_cases hbc : b < c
          · by_cases hcN : c < N
            · by_cases hlt : c - b < 2 * (B.size + 1)
              · simp [hb0, hbc, hcN, hlt, show (0 < b) ↔ (1 ≤ b) by omega]
              · by_cases heq : c - b = 2 * (B.size + 1) <;>
                  simp [hb0, hbc, hcN, hlt, heq, show (0 < b) ↔ (1 ≤ b) by omega]
            · simp [hb0, hbc, hcN, show (0 < b) ↔ (1 ≤ b) by omega]
          · simp [hb0, hbc, show (0 < b) ↔ (1 ≤ b) by omega]
        · simp [hb0, show (0 < b) ↔ (1 ≤ b) by omega]
    simp [h0, h1, h2, h3]
  har_bound N a b c _ := by apply extArity_le; cases bound? <;> dsimp only <;> split_ifs <;> omega
  hwires N a b c _ j _ _ _ _ hj := by
    cases bound? <;> dsimp only at hj ⊢
    all_goals
      simp only [decide_eq_true_eq]
      split_ifs at hj
      all_goals
        replace hj := lt_extArity_elim hj
        dsimp only at hj
        first
        | (left; omega)
        | (split_ifs <;> first
            | (left; omega)
            | (apply hwires_wire4 <;> omega))
  hop := by cases bound? with
    | none => dsimp only; space
    | some _ => dsimp only; space
  har := by cases bound? with
    | none => dsimp only; space
    | some _ => dsimp only; space
  hwire := by cases bound? with
    | none => dsimp only; space [wire4, pack4, stride4]
    | some _ => dsimp only; space [wire4, pack4, stride4]

private def layer11 : GateLayer 11 where
  op N a b c _ :=
    if a = 0 then .ac (.or N)
    else if a = 1 ∧ 1 ≤ b ∧ b < c ∧ c < N then .ac .not
    else if a = 2 ∧ b < N ∧ c < N then .ac (.and 2)
    else .ac (.or 0)
  opNum N a b c _ :=
    if decide (a = 0) then 3 * N + 2
    else if decide (a = 1) then
      (if decide (0 < b) then
        (if decide (b < c) then (if decide (c < N) then 0 else 2) else 2)
      else 2)
    else if decide (a = 2) then (if decide (b < N) then (if decide (c < N) then 7 else 2) else 2)
    else 2
  arity N a b c _ :=
    if decide (a = 0) then N
    else if decide (a = 1) then
      (if decide (0 < b) then
        (if decide (b < c) then (if decide (c < N) then 1 else 0) else 0)
      else 0)
    else if decide (a = 2) then (if decide (b < N) then (if decide (c < N) then 2 else 0) else 0)
    else 0
  wire N a b c _ j :=
    if decide (a = 0) then wire4 N 10 1 j 0 0
    else if decide (a = 1) then wire4 N 10 3 b c 0
    else (if decide (j = 0) then wire4 N 10 2 b 0 0 else wire4 N 7 3 b c 0)
  hop_eq N a b c _ := by
    by_cases h0 : a = 0
    · subst h0; simp [Unbounded.ExtOp.toNat]
    by_cases h1 : a = 1
    · subst h1; by_cases hb0 : 1 ≤ b <;> by_cases hbc : b < c <;> by_cases hcN : c < N <;>
        simp [hb0, hbc, hcN, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
    by_cases h2 : a = 2
    · subst h2; by_cases hbN : b < N <;> by_cases hcN : c < N <;>
        simp [hbN, hcN, Unbounded.ExtOp.toNat]
    simp [h0, h1, h2, Unbounded.ExtOp.toNat]
  har_eq N a b c _ := by
    by_cases h0 : a = 0
    · subst h0; simp
    by_cases h1 : a = 1
    · subst h1; by_cases hb0 : 1 ≤ b <;> by_cases hbc : b < c <;> by_cases hcN : c < N <;>
        simp [hb0, hbc, hcN, show (0 < b) ↔ (1 ≤ b) by omega]
    by_cases h2 : a = 2
    · subst h2; by_cases hbN : b < N <;> by_cases hcN : c < N <;> simp [hbN, hcN]
    simp [h0, h1, h2]
  har_bound N a b c _ := by apply extArity_le; split_ifs <;> omega
  hwires N a b c _ j _ _ _ _ hj := by
    simp only [decide_eq_true_eq]
    split_ifs at hj
    all_goals
      replace hj := lt_extArity_elim hj
      dsimp only at hj
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  har := by space
  hwire := by space [wire4, pack4, stride4]

private def layer12 : GateLayer 12 where
  op N a b c _ :=
    if a = 0 then .ac (.and 5)
    else if a = 1 ∧ 1 ≤ b ∧ b < c ∧ c < N then .ac (.and 2)
    else if a = 2 ∧ b < N then .ac (.or N)
    else .ac (.or 0)
  opNum N a b c _ :=
    if decide (a = 0) then 16
    else if decide (a = 1) then
      (if decide (0 < b) then
        (if decide (b < c) then (if decide (c < N) then 7 else 2) else 2)
      else 2)
    else if decide (a = 2) then (if decide (b < N) then 3 * N + 2 else 2)
    else 2
  arity N a b c _ :=
    if decide (a = 0) then 5
    else if decide (a = 1) then
      (if decide (0 < b) then
        (if decide (b < c) then (if decide (c < N) then 2 else 0) else 0)
      else 0)
    else if decide (a = 2) then (if decide (b < N) then N else 0)
    else 0
  wire N a b c _ j :=
    if decide (a = 0) then
      (if decide (j = 0) then wire4 N 2 2 0 0 0
       else if decide (j = 1) then
         (if decide (0 < N) then wire4 N 2 0 (N - 1) 0 0 else constFalseW N)
       else if decide (j = 2) then wire4 N 3 2 0 0 0
       else if decide (j = 3) then wire4 N 10 0 0 0 0
       else wire4 N 11 0 0 0 0)
    else if decide (a = 1) then
      (if decide (j = 0) then wire4 N 4 0 b c 0 else wire4 N 11 1 b c 0)
    else wire4 N 11 2 j b 0
  hop_eq N a b c _ := by
    by_cases h0 : a = 0
    · subst h0; simp [Unbounded.ExtOp.toNat]
    by_cases h1 : a = 1
    · subst h1; by_cases hb0 : 1 ≤ b <;> by_cases hbc : b < c <;> by_cases hcN : c < N <;>
        simp [hb0, hbc, hcN, show (0 < b) ↔ (1 ≤ b) by omega, Unbounded.ExtOp.toNat]
    by_cases h2 : a = 2
    · subst h2; by_cases hbN : b < N <;> simp [hbN, Unbounded.ExtOp.toNat]
    simp [h0, h1, h2, Unbounded.ExtOp.toNat]
  har_eq N a b c _ := by
    by_cases h0 : a = 0
    · subst h0; simp
    by_cases h1 : a = 1
    · subst h1; by_cases hb0 : 1 ≤ b <;> by_cases hbc : b < c <;> by_cases hcN : c < N <;>
        simp [hb0, hbc, hcN, show (0 < b) ↔ (1 ≤ b) by omega]
    by_cases h2 : a = 2
    · subst h2; by_cases hbN : b < N <;> simp [hbN]
    simp [h0, h1, h2]
  har_bound N a b c _ := by apply extArity_le; split_ifs <;> omega
  hwires N a b c _ j _ _ _ _ hj := by
    simp only [decide_eq_true_eq]
    split_ifs at hj
    all_goals
      replace hj := lt_extArity_elim hj
      dsimp only at hj
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  har := by space
  hwire := by space [constFalseW, wire4, pack4, stride4]

private def layer13 : GateLayer 13 where
  op N a b _ _ :=
    if a = 0 ∧ b < N then .ac (.or N)
    else if (a = 1 ∨ a = 2) ∧ 2 * b + 1 < N then .ac (.and 2)
    else if a = 3 ∧ 2 * b + 1 < N then .ac (.and 3)
    else .ac (.or 0)
  opNum N a b _ _ :=
    if decide (a = 0) then (if decide (b < N) then 3 * N + 2 else 2)
    else if decide (a = 1) then (if decide (2 * b + 1 < N) then 7 else 2)
    else if decide (a = 2) then (if decide (2 * b + 1 < N) then 7 else 2)
    else if decide (a = 3) then (if decide (2 * b + 1 < N) then 10 else 2)
    else 2
  arity N a b _ _ :=
    if decide (a = 0) then (if decide (b < N) then N else 0)
    else if decide (a = 1) then (if decide (2 * b + 1 < N) then 2 else 0)
    else if decide (a = 2) then (if decide (2 * b + 1 < N) then 2 else 0)
    else if decide (a = 3) then (if decide (2 * b + 1 < N) then 3 else 0)
    else 0
  wire N a b _ _ j :=
    if decide (a = 0) then wire4 N 12 1 b j 0
    else if decide (a = 1) then
      (if decide (j = 0) then wire4 N 1 0 (2 * b) 0 0 else wire4 N 3 3 N (b + 1) 0)
    else if decide (a = 2) then
      (if decide (j = 0) then wire4 N 1 0 (2 * b) 0 0 else wire4 N 3 3 N (b / 17 + 1) 0)
    else (if decide (j = 0) then wire4 N 1 0 (2 * b) 0 0
          else if decide (j = 1) then wire4 N 3 3 N (b / 17 + 1) 0
          else if decide (b % 17 = 7) then wire4 N 12 2 (b / 17) 0 0
          else if decide (delimit2BitNat (b % 17) = 1) then constTrueW N else constFalseW N)
  hop_eq N a b _ _ := by
    by_cases h0 : a = 0
    · subst h0; by_cases hbN : b < N <;> simp [hbN, Unbounded.ExtOp.toNat]
    by_cases h1 : a = 1
    · subst h1; by_cases hb2 : 2 * b + 1 < N <;> simp [hb2, Unbounded.ExtOp.toNat]
    by_cases h2 : a = 2
    · subst h2; by_cases hb2 : 2 * b + 1 < N <;> simp [hb2, Unbounded.ExtOp.toNat]
    by_cases h3 : a = 3
    · subst h3; by_cases hb2 : 2 * b + 1 < N <;> simp [hb2, Unbounded.ExtOp.toNat]
    simp [h0, h1, h2, h3, Unbounded.ExtOp.toNat]
  har_eq N a b _ _ := by
    by_cases h0 : a = 0
    · subst h0; by_cases hbN : b < N <;> simp [hbN]
    by_cases h1 : a = 1
    · subst h1; by_cases hb2 : 2 * b + 1 < N <;> simp [hb2]
    by_cases h2 : a = 2
    · subst h2; by_cases hb2 : 2 * b + 1 < N <;> simp [hb2]
    by_cases h3 : a = 3
    · subst h3; by_cases hb2 : 2 * b + 1 < N <;> simp [hb2]
    simp [h0, h1, h2, h3]
  har_bound N a b _ _ := by apply extArity_le; split_ifs <;> omega
  hwires N a b _ _ j _ _ _ _ hj := by
    simp only [decide_eq_true_eq]
    split_ifs at hj
    all_goals
      replace hj := lt_extArity_elim hj
      dsimp only at hj
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  har := by space
  hwire := by space [constTrueW, constFalseW, wire4, pack4, stride4, delimit2BitNat]

private def layer14 : GateLayer 14 where
  op N a b c d :=
    if 2 * a + 1 ≤ b ∧ b < c ∧ c < N ∧ d < N ∧
        2 * (b - (2 * a + 1)) + 3 * d ≤ a ∧
        a < 2 * (b - (2 * a + 1)) + 3 * d + 2 * (c - b + 1) + 3 then
      .ac (.and 3)
    else .ac (.or 0)
  opNum N a b c d :=
    if decide (2 * a < b) then (if decide (b < c) then (if decide (c < N) then
      (if decide (d < N) then (if decide (2 * (b - (2 * a + 1)) + 3 * d < a + 1) then
        (if decide (a < 2 * (b - (2 * a + 1)) + 3 * d + 2 * (c - b + 1) + 3) then 10 else 2)
      else 2) else 2) else 2) else 2) else 2
  arity N a b c d :=
    if decide (2 * a < b) then (if decide (b < c) then (if decide (c < N) then
      (if decide (d < N) then (if decide (2 * (b - (2 * a + 1)) + 3 * d < a + 1) then
        (if decide (a < 2 * (b - (2 * a + 1)) + 3 * d + 2 * (c - b + 1) + 3) then 3 else 0)
      else 0) else 0) else 0) else 0) else 0
  wire N a b c d j :=
    if decide (j = 0) then wire4 N 4 0 b c 0
    else if decide (j = 1) then wire4 N 7 3 b d 0
    else
      let off := a - (2 * (b - (2 * a + 1)) + 3 * d)
      if decide (off < 2 * (c - b + 1)) then
        (if decide (off % 2 = 1) then b + off / 2 else constTrueW N)
      else if decide (off < 2 * (c - b + 1) + 2) then constTrueW N
      else constFalseW N
  hop_eq N a b c d := by
    by_cases h1 : 2 * a + 1 ≤ b
    · by_cases h2 : b < c
      · by_cases h3 : c < N
        · by_cases h4 : d < N
          · by_cases h5 : 2 * (b - (2 * a + 1)) + 3 * d ≤ a
            · by_cases h6 : a < 2 * (b - (2 * a + 1)) + 3 * d + 2 * (c - b + 1) + 3 <;>
                simp [h1, h2, h3, h4, h5, h6, show (2 * a < b) ↔ (2 * a + 1 ≤ b) by omega,
                  Unbounded.ExtOp.toNat]
            · simp [h1, h2, h3, h4, h5, show (2 * a < b) ↔ (2 * a + 1 ≤ b) by omega,
                Unbounded.ExtOp.toNat]
          · simp [h1, h2, h3, h4, show (2 * a < b) ↔ (2 * a + 1 ≤ b) by omega,
              Unbounded.ExtOp.toNat]
        · simp [h1, h2, h3, show (2 * a < b) ↔ (2 * a + 1 ≤ b) by omega, Unbounded.ExtOp.toNat]
      · simp [h1, h2, show (2 * a < b) ↔ (2 * a + 1 ≤ b) by omega, Unbounded.ExtOp.toNat]
    · simp [h1, show (2 * a < b) ↔ (2 * a + 1 ≤ b) by omega, Unbounded.ExtOp.toNat]
  har_eq N a b c d := by
    by_cases h1 : 2 * a + 1 ≤ b
    · by_cases h2 : b < c
      · by_cases h3 : c < N
        · by_cases h4 : d < N
          · by_cases h5 : 2 * (b - (2 * a + 1)) + 3 * d ≤ a
            · by_cases h6 : a < 2 * (b - (2 * a + 1)) + 3 * d + 2 * (c - b + 1) + 3 <;>
                simp [h1, h2, h3, h4, h5, h6, show (2 * a < b) ↔ (2 * a + 1 ≤ b) by omega]
            · simp [h1, h2, h3, h4, h5, show (2 * a < b) ↔ (2 * a + 1 ≤ b) by omega]
          · simp [h1, h2, h3, h4, show (2 * a < b) ↔ (2 * a + 1 ≤ b) by omega]
        · simp [h1, h2, h3, show (2 * a < b) ↔ (2 * a + 1 ≤ b) by omega]
      · simp [h1, h2, show (2 * a < b) ↔ (2 * a + 1 ≤ b) by omega]
    · simp [h1, show (2 * a < b) ↔ (2 * a + 1 ≤ b) by omega]
  har_bound N a b c d := by apply extArity_le; split_ifs <;> omega
  hwires N a b c d j _ _ _ _ hj := by
    dsimp only
    simp only [decide_eq_true_eq]
    split_ifs at hj
    all_goals
      replace hj := lt_extArity_elim hj
      dsimp only at hj
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  har := by space
  hwire := by space [constTrueW, constFalseW, wire4, pack4, stride4]

private def layer15 : GateLayer 15 where
  op N a _ _ _ := if a < 4 then .ac (.or N) else .ac (.or 0)
  opNum N a _ _ _ := if decide (a < 4) then 3 * N + 2 else 2
  arity N a _ _ _ := if decide (a < 4) then N else 0
  wire N a _ _ _ j :=
    if decide (a = 0) then wire4 N 13 0 j 0 0
    else if decide (a = 1) then wire4 N 13 1 j 0 0
    else if decide (a = 2) then wire4 N 13 2 j 0 0
    else wire4 N 13 3 j 0 0
  hop_eq N a _ _ _ := by
    by_cases ha : a < 4 <;> simp [ha, Unbounded.ExtOp.toNat]
  har_eq N a _ _ _ := by by_cases ha : a < 4 <;> simp [ha]
  har_bound N a _ _ _ := by apply extArity_le; split_ifs <;> omega
  hwires N a _ _ _ j _ _ _ _ hj := by
    simp only [decide_eq_true_eq]
    split_ifs at hj
    all_goals
      replace hj := lt_extArity_elim hj
      dsimp only at hj
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  har := by space
  hwire := by space [wire4, pack4, stride4]

private def layer16 : GateLayer 16 where
  op N a b c d :=
    if a = 0 then .ac .not
    else if a = 1 ∧ b < N ∧ c < N ∧ d < N then .ac (.or N)
    else if a = 2 ∧ 2 * b + 1 < N then .ac (.and 2)
    else if a = 3 ∧ 2 * b + 1 < N ∧ c < N ∧ 2 ≤ c ∧ d < 2 ∧ b < c * (2 * c.size + 11) then
      (if d = 0 ∨ initBitAt c b then .ac (.and 2) else .ac (.or 0))
    else .ac (.or 0)
  opNum N a b c d :=
    if decide (a = 0) then 0
    else if decide (a = 1) then
      (if decide (b < N) then
        (if decide (c < N) then (if decide (d < N) then 3 * N + 2 else 2) else 2)
      else 2)
    else if decide (a = 2) then (if decide (2 * b + 1 < N) then 7 else 2)
    else if decide (a = 3) then
      (if decide (2 * b + 1 < N) then (if decide (c < N) then (if decide (2 ≤ c) then
        (if decide (d < 2) then (if decide (b < c * (2 * c.size + 11)) then
          (if decide (d = 0) then 7 else if initBitAt c b then 7 else 2)
        else 2) else 2) else 2) else 2) else 2)
    else 2
  arity N a b c d :=
    if decide (a = 0) then 1
    else if decide (a = 1) then
      (if decide (b < N) then
        (if decide (c < N) then (if decide (d < N) then N else 0) else 0)
      else 0)
    else if decide (a = 2) then (if decide (2 * b + 1 < N) then 2 else 0)
    else if decide (a = 3) then
      (if decide (2 * b + 1 < N) then (if decide (c < N) then (if decide (2 ≤ c) then
        (if decide (d < 2) then (if decide (b < c * (2 * c.size + 11)) then
          (if decide (d = 0) then 2 else if initBitAt c b then 2 else 0)
        else 0) else 0) else 0) else 0) else 0)
    else 0
  wire N a b c d j :=
    if decide (a = 0) then wire4 N 15 0 0 0 0
    else if decide (a = 1) then wire4 N 14 b c d j
    else if decide (a = 2) then
      (if decide (j = 0) then wire4 N 1 0 (2 * b) 0 0
       else
         let pref := 2 * (N - (2 * b + 1))
         if decide (b < pref) then constTrueW N
         else if decide ((b - pref) / 3 + 1 < N + 1) then wire4 N 3 3 N ((b - pref) / 3 + 1) 0
         else constFalseW N)
    else (if decide (j = 0) then wire4 N 1 0 (2 * b) 0 0 else wire4 N 7 3 N c 0)
  hop_eq N a b c d := by
    by_cases h0 : a = 0
    · subst h0; simp [Unbounded.ExtOp.toNat]
    by_cases h1 : a = 1
    · subst h1; by_cases hb : b < N <;> by_cases hc : c < N <;> by_cases hd : d < N <;>
        simp [hb, hc, hd, Unbounded.ExtOp.toNat]
    by_cases h2 : a = 2
    · subst h2; by_cases hb2 : 2 * b + 1 < N <;> simp [hb2, Unbounded.ExtOp.toNat]
    by_cases h3 : a = 3
    · subst h3
      by_cases hb2 : 2 * b + 1 < N
      · by_cases hcN : c < N
        · by_cases hc2 : 2 ≤ c
          · by_cases hd2 : d < 2
            · by_cases hlen : b < c * (2 * c.size + 11)
              · by_cases hd0 : d = 0 <;> by_cases hit : initBitAt c b = true <;>
                  simp [hb2, hcN, hc2, hd2, hlen, hd0, hit, Unbounded.ExtOp.toNat]
              · simp [hb2, hcN, hc2, hd2, hlen, Unbounded.ExtOp.toNat]
            · simp [hb2, hcN, hc2, hd2, Unbounded.ExtOp.toNat]
          · simp [hb2, hcN, hc2, Unbounded.ExtOp.toNat]
        · simp [hb2, hcN, Unbounded.ExtOp.toNat]
      · simp [hb2, Unbounded.ExtOp.toNat]
    simp [h0, h1, h2, h3, Unbounded.ExtOp.toNat]
  har_eq N a b c d := by
    by_cases h0 : a = 0
    · subst h0; simp
    by_cases h1 : a = 1
    · subst h1; by_cases hb : b < N <;> by_cases hc : c < N <;> by_cases hd : d < N <;>
        simp [hb, hc, hd]
    by_cases h2 : a = 2
    · subst h2; by_cases hb2 : 2 * b + 1 < N <;> simp [hb2]
    by_cases h3 : a = 3
    · subst h3
      by_cases hb2 : 2 * b + 1 < N
      · by_cases hcN : c < N
        · by_cases hc2 : 2 ≤ c
          · by_cases hd2 : d < 2
            · by_cases hlen : b < c * (2 * c.size + 11)
              · by_cases hd0 : d = 0 <;> by_cases hit : initBitAt c b = true <;>
                  simp [hb2, hcN, hc2, hd2, hlen, hd0, hit]
              · simp [hb2, hcN, hc2, hd2, hlen]
            · simp [hb2, hcN, hc2, hd2]
          · simp [hb2, hcN, hc2]
        · simp [hb2, hcN]
      · simp [hb2]
    simp [h0, h1, h2, h3]
  har_bound N a b c d := by apply extArity_le; split_ifs <;> omega
  hwires N a b c d j _ _ _ _ hj := by
    dsimp only
    simp only [decide_eq_true_eq]
    split_ifs at hj
    all_goals
      replace hj := lt_extArity_elim hj
      dsimp only at hj
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by
    have hszU : ComputableInSpace (fun u : U5 => u.2.1.2.size) encU5 encNat
        (fun u => (encU5 u).length) :=
      ComputableInSpace.budget_comp_linear natSize_inSpace (by space)
    have hpair : ComputableInSpace (fun u : U5 => (u.2.1.2, u.2.1.1))
        encU5 (encProd encNat encNat) (fun u => (encU5 u).length) := by space
    have hitU : ComputableInSpace (fun u : U5 => initBitAt u.2.1.2 u.2.1.1) encU5 encBool
        (fun u => (encU5 u).length) :=
      ComputableInSpace.budget_comp_linear initBitAt_inSpace hpair
    space
  har := by
    have hszU : ComputableInSpace (fun u : U5 => u.2.1.2.size) encU5 encNat
        (fun u => (encU5 u).length) :=
      ComputableInSpace.budget_comp_linear natSize_inSpace (by space)
    have hpair : ComputableInSpace (fun u : U5 => (u.2.1.2, u.2.1.1))
        encU5 (encProd encNat encNat) (fun u => (encU5 u).length) := by space
    have hitU : ComputableInSpace (fun u : U5 => initBitAt u.2.1.2 u.2.1.1) encU5 encBool
        (fun u => (encU5 u).length) :=
      ComputableInSpace.budget_comp_linear initBitAt_inSpace hpair
    space
  hwire := by space [constTrueW, constFalseW, wire4, pack4, stride4]

private def layer17 : GateLayer 17 where
  op N a b c d :=
    if a = 0 then .ac (.and 2)
    else if a = 1 ∧ b < N ∧ c < N then .ac (.or N)
    else if a = 2 then .ac (.or N)
    else if a = 3 ∧ b < N ∧ d < 2 then .ac (.or N)
    else .ac (.or 0)
  opNum N a b c d :=
    if decide (a = 0) then 7
    else if decide (a = 1) then
      (if decide (b < N) then (if decide (c < N) then 3 * N + 2 else 2) else 2)
    else if decide (a = 2) then 3 * N + 2
    else if decide (a = 3) then
      (if decide (b < N) then (if decide (d < 2) then 3 * N + 2 else 2) else 2)
    else 2
  arity N a b c d :=
    if decide (a = 0) then 2
    else if decide (a = 1) then (if decide (b < N) then (if decide (c < N) then N else 0) else 0)
    else if decide (a = 2) then N
    else if decide (a = 3) then (if decide (b < N) then (if decide (d < 2) then N else 0) else 0)
    else 0
  wire N a b c d j :=
    if decide (a = 0) then (if decide (j = 0) then wire4 N 12 0 0 0 0 else wire4 N 16 0 0 0 0)
    else if decide (a = 1) then wire4 N 16 1 b c j
    else if decide (a = 2) then
      (if decide (2 * j + 1 < N) then wire4 N 16 2 j 0 0 else constFalseW N)
    else wire4 N 16 3 b j d
  hop_eq N a b c d := by
    by_cases h0 : a = 0
    · subst h0; simp [Unbounded.ExtOp.toNat]
    by_cases h1 : a = 1
    · subst h1; by_cases hb : b < N <;> by_cases hc : c < N <;> simp [hb, hc, Unbounded.ExtOp.toNat]
    by_cases h2 : a = 2
    · subst h2; simp [Unbounded.ExtOp.toNat]
    by_cases h3 : a = 3
    · subst h3; by_cases hb : b < N <;> by_cases hd : d < 2 <;> simp [hb, hd, Unbounded.ExtOp.toNat]
    simp [h0, h1, h2, h3, Unbounded.ExtOp.toNat]
  har_eq N a b c d := by
    by_cases h0 : a = 0
    · subst h0; simp
    by_cases h1 : a = 1
    · subst h1; by_cases hb : b < N <;> by_cases hc : c < N <;> simp [hb, hc]
    by_cases h2 : a = 2
    · subst h2; simp
    by_cases h3 : a = 3
    · subst h3; by_cases hb : b < N <;> by_cases hd : d < 2 <;> simp [hb, hd]
    simp [h0, h1, h2, h3]
  har_bound N a b c d := by apply extArity_le; split_ifs <;> omega
  hwires N a b c d j _ _ _ _ hj := by
    simp only [decide_eq_true_eq]
    split_ifs at hj
    all_goals
      replace hj := lt_extArity_elim hj
      dsimp only at hj
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  har := by space
  hwire := by space [constFalseW, wire4, pack4, stride4]

private def layer18 : GateLayer 18 where
  op N a b _ _ :=
    if a = 0 ∧ b < N then .ac (.or N)
    else if a = 1 ∧ b < 2 then .ac (.or N)
    else .ac (.or 0)
  opNum N a b _ _ :=
    if decide (a = 0) then (if decide (b < N) then 3 * N + 2 else 2)
    else if decide (a = 1) then (if decide (b < 2) then 3 * N + 2 else 2)
    else 2
  arity N a b _ _ :=
    if decide (a = 0) then (if decide (b < N) then N else 0)
    else if decide (a = 1) then (if decide (b < 2) then N else 0)
    else 0
  wire N a b _ _ j :=
    if decide (a = 0) then wire4 N 17 1 b j 0
    else if decide (2 * j + 1 < N) then wire4 N 17 3 j 0 b else constFalseW N
  hop_eq N a b _ _ := by
    by_cases h0 : a = 0
    · subst h0; by_cases hb : b < N <;> simp [hb, Unbounded.ExtOp.toNat]
    by_cases h1 : a = 1
    · subst h1; by_cases hb2 : b < 2 <;> simp [hb2, Unbounded.ExtOp.toNat]
    simp [h0, h1, Unbounded.ExtOp.toNat]
  har_eq N a b _ _ := by
    by_cases h0 : a = 0
    · subst h0; by_cases hb : b < N <;> simp [hb]
    by_cases h1 : a = 1
    · subst h1; by_cases hb2 : b < 2 <;> simp [hb2]
    simp [h0, h1]
  har_bound N a b _ _ := by apply extArity_le; split_ifs <;> omega
  hwires N a b _ _ j _ _ _ _ hj := by
    simp only [decide_eq_true_eq]
    split_ifs at hj
    all_goals
      replace hj := lt_extArity_elim hj
      dsimp only at hj
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  har := by space
  hwire := by space [constFalseW, wire4, pack4, stride4]

private def layer19 : GateLayer 19 where
  op N a b _ _ := if a = 0 ∧ 2 * b + 1 < N then .ac (.and 2) else .ac (.or 0)
  opNum N a b _ _ := if decide (a = 0) then (if decide (2 * b + 1 < N) then 7 else 2) else 2
  arity N a b _ _ := if decide (a = 0) then (if decide (2 * b + 1 < N) then 2 else 0) else 0
  wire N _ b _ _ j := if decide (j = 0) then wire4 N 1 0 (2 * b) 0 0 else wire4 N 18 0 b 0 0
  hop_eq N a b _ _ := by
    by_cases h0 : a = 0 <;> by_cases hb : 2 * b + 1 < N <;> simp [h0, hb, Unbounded.ExtOp.toNat]
  har_eq N a b _ _ := by by_cases h0 : a = 0 <;> by_cases hb : 2 * b + 1 < N <;> simp [h0, hb]
  har_bound N a b _ _ := by apply extArity_le; split_ifs <;> omega
  hwires N a b _ _ j _ _ _ _ hj := by
    simp only [decide_eq_true_eq]
    split_ifs at hj
    all_goals
      replace hj := lt_extArity_elim hj
      dsimp only at hj
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  har := by space
  hwire := by space [wire4, pack4, stride4]

private def layer20 : GateLayer 20 where
  op N a _ _ _ := if a = 0 then .ac (.or N) else .ac (.or 0)
  opNum N a _ _ _ := if decide (a = 0) then 3 * N + 2 else 2
  arity N a _ _ _ := if decide (a = 0) then N else 0
  wire N _ _ _ _ j := if decide (2 * j + 1 < N) then wire4 N 19 0 j 0 0 else constFalseW N
  hop_eq N a _ _ _ := by
    by_cases h0 : a = 0 <;> simp [h0, Unbounded.ExtOp.toNat]
  har_eq N a _ _ _ := by by_cases h0 : a = 0 <;> simp [h0]
  har_bound N a _ _ _ := by apply extArity_le; split_ifs <;> omega
  hwires N a _ _ _ j _ _ _ _ hj := by
    simp only [decide_eq_true_eq]
    split_ifs at hj
    all_goals
      replace hj := lt_extArity_elim hj
      dsimp only at hj
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  har := by space
  hwire := by space [constFalseW, wire4, pack4, stride4]

private def layer21 (q : MaxTCQuery) : GateLayer 21 where
  op _ a _ _ _ := if a = 0 then .ac (.and 2) else .ac (.or 0)
  opNum _ a _ _ _ := if decide (a = 0) then 7 else 2
  arity _ a _ _ _ := if decide (a = 0) then 2 else 0
  wire N _ _ _ _ j :=
    if decide (j = 0) then
      match q.bound? with
      | some _ => wire4 N 17 0 0 0 0
      | none => wire4 N 12 0 0 0 0
    else match q with
      | .valid | .validB _ => constTrueW N
      | .shape | .shapeB _ => wire4 N 15 1 0 0 0
      | .rescaledLen => wire4 N 15 2 0 0 0
      | .rescaledBit => wire4 N 15 3 0 0 0
      | .boundedLen _ => wire4 N 17 2 0 0 0
      | .boundedBit _ => wire4 N 20 0 0 0 0
      | .initLen | .initLenB _ => wire4 N 18 1 0 0 0
      | .initBit | .initBitB _ => wire4 N 18 1 1 0 0
  hop_eq _ a _ _ _ := by
    by_cases h0 : a = 0 <;> simp [h0, Unbounded.ExtOp.toNat]
  har_eq _ a _ _ _ := by by_cases h0 : a = 0 <;> simp [h0]
  har_bound _ a _ _ _ := by apply extArity_le; split_ifs <;> omega
  hwires N a _ _ _ j _ _ _ _ hj := by
    split_ifs at hj
    · replace hj := lt_extArity_elim hj
      split_ifs
      · cases q.bound? <;> apply hwires_wire4 <;> omega
      · cases q <;> apply hwires_wire4 <;> omega
    · replace hj := lt_extArity_elim hj; left; omega
  hop := by space
  har := by space
  hwire := by
    cases q <;> dsimp only [MaxTCQuery.bound?] <;>
      first | space [constTrueW, wire4, pack4, stride4] | space [wire4, pack4, stride4]

private def getLayer (q : MaxTCQuery) (l : ℕ) : Σ k, GateLayer k :=
  match l with
  | 0 => ⟨0, layer0⟩ | 1 => ⟨1, layer1⟩ | 2 => ⟨2, layer2⟩ | 3 => ⟨3, layer3⟩
  | 4 => ⟨4, layer4⟩ | 5 => ⟨5, layer5⟩ | 6 => ⟨6, layer6⟩ | 7 => ⟨7, layer7⟩
  | 8 => ⟨8, layer8 q.bound?⟩ | 9 => ⟨9, layer9 q.bound?⟩ | 10 => ⟨10, layer10 q.bound?⟩
  | 11 => ⟨11, layer11⟩ | 12 => ⟨12, layer12⟩ | 13 => ⟨13, layer13⟩ | 14 => ⟨14, layer14⟩
  | 15 => ⟨15, layer15⟩ | 16 => ⟨16, layer16⟩ | 17 => ⟨17, layer17⟩ | 18 => ⟨18, layer18⟩
  | 19 => ⟨19, layer19⟩ | 20 => ⟨20, layer20⟩ | _ => ⟨21, layer21 q⟩

private theorem getLayer_0 (q : MaxTCQuery) : getLayer q 0 = ⟨0, layer0⟩ := rfl
private theorem getLayer_1 (q : MaxTCQuery) : getLayer q 1 = ⟨1, layer1⟩ := rfl
private theorem getLayer_2 (q : MaxTCQuery) : getLayer q 2 = ⟨2, layer2⟩ := rfl
private theorem getLayer_3 (q : MaxTCQuery) : getLayer q 3 = ⟨3, layer3⟩ := rfl
private theorem getLayer_4 (q : MaxTCQuery) : getLayer q 4 = ⟨4, layer4⟩ := rfl
private theorem getLayer_5 (q : MaxTCQuery) : getLayer q 5 = ⟨5, layer5⟩ := rfl
private theorem getLayer_6 (q : MaxTCQuery) : getLayer q 6 = ⟨6, layer6⟩ := rfl
private theorem getLayer_7 (q : MaxTCQuery) : getLayer q 7 = ⟨7, layer7⟩ := rfl
private theorem getLayer_8 (q : MaxTCQuery) : getLayer q 8 = ⟨8, layer8 q.bound?⟩ := rfl
private theorem getLayer_9 (q : MaxTCQuery) : getLayer q 9 = ⟨9, layer9 q.bound?⟩ := rfl
private theorem getLayer_10 (q : MaxTCQuery) : getLayer q 10 = ⟨10, layer10 q.bound?⟩ := rfl
private theorem getLayer_11 (q : MaxTCQuery) : getLayer q 11 = ⟨11, layer11⟩ := rfl
private theorem getLayer_12 (q : MaxTCQuery) : getLayer q 12 = ⟨12, layer12⟩ := rfl
private theorem getLayer_13 (q : MaxTCQuery) : getLayer q 13 = ⟨13, layer13⟩ := rfl
private theorem getLayer_14 (q : MaxTCQuery) : getLayer q 14 = ⟨14, layer14⟩ := rfl
private theorem getLayer_15 (q : MaxTCQuery) : getLayer q 15 = ⟨15, layer15⟩ := rfl
private theorem getLayer_16 (q : MaxTCQuery) : getLayer q 16 = ⟨16, layer16⟩ := rfl
private theorem getLayer_17 (q : MaxTCQuery) : getLayer q 17 = ⟨17, layer17⟩ := rfl
private theorem getLayer_18 (q : MaxTCQuery) : getLayer q 18 = ⟨18, layer18⟩ := rfl
private theorem getLayer_19 (q : MaxTCQuery) : getLayer q 19 = ⟨19, layer19⟩ := rfl
private theorem getLayer_20 (q : MaxTCQuery) : getLayer q 20 = ⟨20, layer20⟩ := rfl
private theorem getLayer_21 (q : MaxTCQuery) : getLayer q 21 = ⟨21, layer21 q⟩ := rfl

private theorem getLayer_fst_eq (q : MaxTCQuery) {l : ℕ} (hl : l < 22) :
    (getLayer q l).1 = l := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | l <;> first | omega | rfl

private theorem getLayer_ge_21 (q : MaxTCQuery) {l : ℕ} (hl : 21 ≤ l) :
    getLayer q l = ⟨21, layer21 q⟩ := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | l <;> first | omega | rfl

private def layerIdx (g N : ℕ) : ℕ := g / stride4 N
private def coordA (g N : ℕ) : ℕ := (g % stride4 N) % (N + 4)
private def coordB (g N : ℕ) : ℕ := ((g % stride4 N) / (N + 4)) % (N + 4)
private def coordC (g N : ℕ) : ℕ := ((g % stride4 N) / ((N + 4) * (N + 4))) % (N + 4)
private def coordD (g N : ℕ) : ℕ := (g % stride4 N) / ((N + 4) * (N + 4) * (N + 4))

private def maxTCOp (q : MaxTCQuery) (N g : ℕ) : Unbounded.ExtOp :=
  (getLayer q (layerIdx g N)).2.op N (coordA g N) (coordB g N) (coordC g N) (coordD g N)

private def maxTCWireAt (q : MaxTCQuery) (N g j : ℕ) : ℕ :=
  (getLayer q (layerIdx g N)).2.wire N (coordA g N) (coordB g N) (coordC g N) (coordD g N) j

private theorem coord_lt (g N : ℕ) :
    coordA g N < N + 4 ∧ coordB g N < N + 4 ∧ coordC g N < N + 4 ∧ coordD g N < N + 4 := by
  have hs_pos : 0 < stride4 N := stride4_pos N
  have hmod : g % stride4 N < (N + 4) * (N + 4) * (N + 4) * (N + 4) := by
    simpa [stride4, pow_succ, Nat.mul_assoc] using Nat.mod_lt g hs_pos
  refine ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_⟩
  dsimp [coordD]
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  simpa [Nat.mul_assoc] using hmod

private theorem maxTC_wire_bounds (q : MaxTCQuery) (N g : ℕ) (hg : g < 22 * stride4 N)
    (j : ℕ) (hj : j < (maxTCOp q N g).arity) :
    maxTCWireAt q N g j < N + g ∧
      (N ≤ maxTCWireAt q N g j → layerIdx (maxTCWireAt q N g j - N) N < layerIdx g N) := by
  have hs_pos : 0 < stride4 N := stride4_pos N
  have hl : layerIdx g N < 22 :=
    (Nat.div_lt_iff_lt_mul hs_pos).mpr (by simpa [Nat.mul_comm] using hg)
  obtain ⟨ha, hb, hc, hd⟩ := coord_lt g N
  have hw := (getLayer q (layerIdx g N)).2.hwires N (coordA g N) (coordB g N) (coordC g N)
    (coordD g N) j ha hb hc hd hj
  rcases hw with hwN | ⟨l', a', b', c', d', hll', ha', hb', hc', hd', hweq⟩
  · exact ⟨by simpa [maxTCWireAt] using Nat.lt_of_lt_of_le hwN (Nat.le_add_right N g),
      fun h => absurd hwN (not_lt_of_ge (by simpa [maxTCWireAt] using h))⟩
  · rw [getLayer_fst_eq q hl] at hll'
    have hg_ge : layerIdx g N * stride4 N ≤ g := Nat.div_mul_le_self g (stride4 N)
    have hp' := pack4_lt_stride4 ha' hb' hc' hd'
    have hmul : (l' + 1) * stride4 N ≤ layerIdx g N * stride4 N := Nat.mul_le_mul_right _ hll'
    rw [Nat.add_mul, one_mul] at hmul
    dsimp only [maxTCWireAt]
    rw [hweq]
    refine ⟨by dsimp [wire4]; omega, fun _ => ?_⟩
    dsimp [layerIdx, wire4]
    rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_div_right _ _ hs_pos,
      Nat.div_eq_of_lt hp', Nat.zero_add]
    exact hll'

private theorem maxTC_slot_le (q : MaxTCQuery) (N g : ℕ) :
    (maxTCOp q N g).toNat + (maxTCOp q N g).arity + 2 ≤ 8 * N + 25 := by
  have har := (getLayer q (layerIdx g N)).2.har_bound N (coordA g N) (coordB g N) (coordC g N)
    (coordD g N)
  dsimp [maxTCOp]
  cases hop : (getLayer q (layerIdx g N)).2.op N (coordA g N) (coordB g N) (coordC g N)
      (coordD g N) with
  | ac op =>
    cases op with
    | not => simp [Unbounded.ExtOp.toNat, Unbounded.ExtOp.arity, Unbounded.Op.arity]
    | and m | or m =>
      simp only [hop, Unbounded.ExtOp.arity, Unbounded.Op.arity] at har
      simp [Unbounded.ExtOp.toNat, Unbounded.ExtOp.arity, Unbounded.Op.arity]
      omega
  | gate m =>
    simp only [hop, Unbounded.ExtOp.arity] at har
    simp [Unbounded.ExtOp.toNat, Unbounded.ExtOp.arity]
    omega

private def layerOpNumList (q : MaxTCQuery) : List (U5 → ℕ) :=
  (List.range 21).map fun l u => (getLayer q l).2.opNum u.1.1 u.1.2 u.2.1.1 u.2.1.2 u.2.2

private def layerArityList (q : MaxTCQuery) : List (U5 → ℕ) :=
  (List.range 21).map fun l u => (getLayer q l).2.arity u.1.1 u.1.2 u.2.1.1 u.2.1.2 u.2.2

private def layerWireList (q : MaxTCQuery) : List (U5 × ℕ → ℕ) :=
  (List.range 21).map fun l u =>
    (getLayer q l).2.wire u.1.1.1 u.1.1.2 u.1.2.1.1 u.1.2.1.2 u.1.2.2 u.2

private theorem extractU5_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ => ((p.1, coordA p.2 p.1),
      ((coordB p.2 p.1, coordC p.2 p.1), coordD p.2 p.1)))
      (encProd encNat encNat) encU5 (fun p => (encProd encNat encNat p).length) := by
  space [coordA, coordB, coordC, coordD, stride4]

private theorem maxTC_hopNum (q : MaxTCQuery) :
    ComputableInSpace (fun p : ℕ × ℕ => (maxTCOp q p.1 p.2).toNat)
      (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length := by
  let extract (p : ℕ × ℕ) : U5 × ℕ :=
    (((p.1, coordA p.2 p.1), ((coordB p.2 p.1, coordC p.2 p.1), coordD p.2 p.1)),
      layerIdx p.2 p.1)
  have hext : ComputableInSpace extract (encProd encNat encNat) (encProd encU5 encNat)
      fun p => (encProd encNat encNat p).length :=
    ComputableInSpace.budget_prod extractU5_inSpace (by space [layerIdx, stride4])
  have hdisp := ComputableInSpace.dispatch (encB := encNat) (layerOpNumList q)
    (fun u => (layer21 q).opNum u.1.1 u.1.2 u.2.1.1 u.2.1.2 u.2.2)
    (fun (f : U5 → ℕ) (v : U5 × ℕ) => f v.1)
    (fun f hf => ?_)
    (ComputableInSpace.snd encU5 encNat)
  · refine (ComputableInSpace.budget_comp_linear hdisp hext).of_enc_eq fun p => ?_
    apply congrArg encNat
    have heq := (getLayer q (layerIdx p.2 p.1)).2.hop_eq p.1 (coordA p.2 p.1) (coordB p.2 p.1)
      (coordC p.2 p.1) (coordD p.2 p.1)
    dsimp [maxTCOp, extract]
    rw [heq]
    by_cases hl : layerIdx p.2 p.1 < 21
    · rw [layerOpNumList, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hl, Option.map_some, Option.getD_some]
    · rw [layerOpNumList, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none (by simp; omega), Option.map_none, Option.getD_none,
        getLayer_ge_21 q (Nat.le_of_not_lt hl)]
  · rcases List.mem_cons.mp hf with rfl | hmem
    · exact ComputableInSpace.budget_comp_linear (layer21 q).hop
        (ComputableInSpace.fst encU5 encNat)
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hmem
      exact ComputableInSpace.budget_comp_linear (getLayer q l).2.hop
        (ComputableInSpace.fst encU5 encNat)

private theorem maxTC_harity (q : MaxTCQuery) :
    ComputableInSpace (fun p : ℕ × ℕ => (maxTCOp q p.1 p.2).arity)
      (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length := by
  let extract (p : ℕ × ℕ) : U5 × ℕ :=
    (((p.1, coordA p.2 p.1), ((coordB p.2 p.1, coordC p.2 p.1), coordD p.2 p.1)),
      layerIdx p.2 p.1)
  have hext : ComputableInSpace extract (encProd encNat encNat) (encProd encU5 encNat)
      fun p => (encProd encNat encNat p).length :=
    ComputableInSpace.budget_prod extractU5_inSpace (by space [layerIdx, stride4])
  have hdisp := ComputableInSpace.dispatch (encB := encNat) (layerArityList q)
    (fun u => (layer21 q).arity u.1.1 u.1.2 u.2.1.1 u.2.1.2 u.2.2)
    (fun (f : U5 → ℕ) (v : U5 × ℕ) => f v.1)
    (fun f hf => ?_)
    (ComputableInSpace.snd encU5 encNat)
  · refine (ComputableInSpace.budget_comp_linear hdisp hext).of_enc_eq fun p => ?_
    apply congrArg encNat
    have heq := (getLayer q (layerIdx p.2 p.1)).2.har_eq p.1 (coordA p.2 p.1) (coordB p.2 p.1)
      (coordC p.2 p.1) (coordD p.2 p.1)
    dsimp [maxTCOp, extract]
    rw [heq]
    by_cases hl : layerIdx p.2 p.1 < 21
    · rw [layerArityList, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hl, Option.map_some, Option.getD_some]
    · rw [layerArityList, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none (by simp; omega), Option.map_none, Option.getD_none,
        getLayer_ge_21 q (Nat.le_of_not_lt hl)]
  · rcases List.mem_cons.mp hf with rfl | hmem
    · exact ComputableInSpace.budget_comp_linear (layer21 q).har
        (ComputableInSpace.fst encU5 encNat)
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hmem
      exact ComputableInSpace.budget_comp_linear (getLayer q l).2.har
        (ComputableInSpace.fst encU5 encNat)

private theorem maxTC_hwireAt (q : MaxTCQuery) :
    ComputableInSpace (fun p : (ℕ × ℕ) × ℕ => maxTCWireAt q p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encNat) encNat) encNat
      fun p => (encProd (encProd encNat encNat) encNat p).length := by
  let extract (p : (ℕ × ℕ) × ℕ) : (U5 × ℕ) × ℕ :=
    (((((p.1.1, coordA p.1.2 p.1.1), ((coordB p.1.2 p.1.1, coordC p.1.2 p.1.1),
      coordD p.1.2 p.1.1)), p.2)), layerIdx p.1.2 p.1.1)
  have hlayer : ComputableInSpace (fun p : ℕ × ℕ => layerIdx p.2 p.1)
      (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length := by
    space [layerIdx, stride4]
  have hext : ComputableInSpace extract (encProd (encProd encNat encNat) encNat)
      (encProd (encProd encU5 encNat) encNat)
      fun p => (encProd (encProd encNat encNat) encNat p).length :=
    ComputableInSpace.budget_prod
      (ComputableInSpace.budget_prod
        (ComputableInSpace.budget_comp_linear extractU5_inSpace
          (ComputableInSpace.fst (encProd encNat encNat) encNat))
        (ComputableInSpace.snd (encProd encNat encNat) encNat))
      (ComputableInSpace.budget_comp_linear hlayer
        (ComputableInSpace.fst (encProd encNat encNat) encNat))
  have hdisp := ComputableInSpace.dispatch (encB := encNat) (layerWireList q)
    (fun u => (layer21 q).wire u.1.1.1 u.1.1.2 u.1.2.1.1 u.1.2.1.2 u.1.2.2 u.2)
    (fun (f : U5 × ℕ → ℕ) (v : (U5 × ℕ) × ℕ) => f v.1)
    (fun f hf => ?_)
    (ComputableInSpace.snd (encProd encU5 encNat) encNat)
  · refine (ComputableInSpace.budget_comp_linear hdisp hext).of_enc_eq fun p => ?_
    apply congrArg encNat
    dsimp [maxTCWireAt, extract]
    by_cases hl : layerIdx p.1.2 p.1.1 < 21
    · rw [layerWireList, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hl, Option.map_some, Option.getD_some]
    · rw [layerWireList, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none (by simp; omega), Option.map_none, Option.getD_none,
        getLayer_ge_21 q (Nat.le_of_not_lt hl)]
  · rcases List.mem_cons.mp hf with rfl | hmem
    · exact ComputableInSpace.budget_comp_linear (layer21 q).hwire
        (ComputableInSpace.fst (encProd encU5 encNat) encNat)
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hmem
      exact ComputableInSpace.budget_comp_linear (getLayer q l).2.hwire
        (ComputableInSpace.fst (encProd encU5 encNat) encNat)

private def maxTC (q : MaxTCQuery) : LayeredTCSpec 22 where
  numG N := 22 * stride4 N
  maxSlot N := 8 * N + 25
  outW N := wire4 N 21 0 0 0 0
  op := maxTCOp q
  wireAt := maxTCWireAt q
  layer N g := layerIdx g N + 1
  polyG := by dsimp [stride4]; fun_prop
  polyS := by fun_prop
  outW_lt N := by
    have hp : pack4 N 0 0 0 0 < stride4 N :=
      pack4_lt_stride4 (by omega) (by omega) (by omega) (by omega)
    dsimp [wire4]
    omega
  wireAt_lt N g j := (maxTC_wire_bounds q N g.val g.isLt j.val j.isLt).1
  slot_le N g _ := maxTC_slot_le q N g
  layer_pos N g _ := Nat.le_add_left 1 _
  layer_le N g hg := by
    have hs_pos : 0 < stride4 N := stride4_pos N
    exact (Nat.div_lt_iff_lt_mul hs_pos).mpr (by simpa [Nat.mul_comm] using hg)
  wire_layer_lt N g j hge :=
    Nat.add_lt_add_right ((maxTC_wire_bounds q N g.val g.isLt j.val j.isLt).2 hge) 1
  hnumG := by space [stride4]
  hmaxSlot := by space
  houtW := by space [wire4, stride4, pack4]
  hopNum := maxTC_hopNum q
  harity := maxTC_harity q
  hwireAt := maxTC_hwireAt q


/-! ### Part 5b: Semantic evaluation of `maxTC` -/

private def xBit {N : ℕ} (x : BitString N) (i : ℕ) : Bool :=
  if h : i < N then x ⟨i, h⟩ else false

private def pFirstFalse {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && !xBit x b && decide (∀ r < b, xBit x r = true)

private def pTermSpan {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (b < c ∧ c < N ∧ (c - b) % 2 = 1) && !xBit x b && !xBit x c &&
    decide (∀ r < c, b < r → xBit x r = true)

private def pIsTerm {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ q < b, pTermSpan x q b = true)

private def pEqBit {N : ℕ} (x : BitString N) (b c d : ℕ) : Bool :=
  decide (b < N ∧ c < N ∧ d < N ∧ b + d < N ∧ c + d < N) &&
    decide (xBit x (b + d) = xBit x (c + d))

private def pValidPrefix {N : ℕ} (x : BitString N) : Bool :=
  decide (∃ j < N, 2 * j + 1 < N ∧ pFirstFalse x (2 * j) = true)

private def pIsStart {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < N) && (pFirstFalse x (b - 1) || pIsTerm x (b - 1))

private def pTwoOrMore {N : ℕ} (x : BitString N) : Bool :=
  decide (∃ j < N - 1, pIsTerm x j = true)

private def pCountGe {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (b ≤ N ∧ c ≤ N) && decide (c ≤ ∑ j ∈ Finset.range b, (pIsTerm x j).toNat)

private def pIsFrame {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N) && pIsStart x b && pIsTerm x c &&
    decide (∀ r, b ≤ r → r < c → pIsTerm x r = false)

private def pGoodData {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b + 4 ≤ c ∧ c < N ∧ (c - b) % 2 = 0) && !xBit x (b + 1) && xBit x (c - 1)

private def pWinsAt {N : ℕ} (x : BitString N) (a b c d : ℕ) : Bool :=
  decide (a < N ∧ 1 ≤ b ∧ b < c ∧ c < N ∧ 3 ≤ d ∧ d < c - b ∧ d % 2 = 1 ∧ a + (c - b) < N) &&
    !xBit x (a + d) && xBit x (b + d) &&
    decide (∀ δ' < c - b, d < δ' → δ' % 2 = 1 → xBit x (a + δ') = xBit x (b + δ'))

private def pSameLenBeats {N : ℕ} (x : BitString N) (b c d : ℕ) : Bool :=
  decide (b < N ∧ 1 ≤ c ∧ c < d ∧ d < N ∧ b ≠ c ∧ b + (d - c) < N) &&
    decide (∃ δ < d - c, 3 ≤ δ ∧ δ % 2 = 1 ∧ pWinsAt x b c d δ = true)

private def pLenExists {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ s < N, 1 ≤ s ∧ s + b < N ∧ pIsFrame x s (s + b) = true)

private def pBadFrame {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  if b = c then decide (1 ≤ b ∧ b < N) && pIsStart x b && pIsTerm x b
  else decide (1 ≤ b ∧ b < c ∧ c < N) && pIsFrame x b c && !pGoodData x b c

private def pLenGe {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b ≤ N) && decide (∃ d < N, b ≤ d ∧ pLenExists x d = true)

private def pBeatsOrNotFrame {N : ℕ} (x : BitString N) (b c d : ℕ) : Bool :=
  decide (b < N ∧ 1 ≤ c ∧ c < d ∧ d < N) &&
    (decide (b = c) || decide (b = 0) ||
      (if b + (d - c) < N then !pIsFrame x b (b + (d - c)) || pSameLenBeats x b c d else true))

private def pCountEq {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (b ≤ N ∧ c < N) && decide (c = ∑ j ∈ Finset.range b, (pIsTerm x j).toNat)

private def pBadAtS {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ p < N, pBadFrame x b p = true)

private def pAllSameLenBeats {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N) && decide (∀ s' < N, pBeatsOrNotFrame x s' b c = true)

private def pEqB (B : ℕ) {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N ∧ c - b = 2 * (B.size + 1)) &&
    decide (∀ j < B.size, xBit x (b + 3 + 2 * j) = B.testBit j)

private def pAnyBad {N : ℕ} (x : BitString N) : Bool :=
  decide (∃ s < N, pBadAtS x s = true)

private def pStrictMax {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N) && pIsFrame x b c && !pLenGe x (c - b + 1) &&
    pAllSameLenBeats x b c

private def pLtBAt (B : ℕ) {N : ℕ} (x : BitString N) (b c d : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N ∧ c - b = 2 * (B.size + 1) ∧ d < B.size ∧ B.testBit d = true) &&
    !xBit x (b + 3 + 2 * d) &&
    decide (∀ j < B.size - d, 1 ≤ j → xBit x (b + 3 + 2 * (d + j)) = B.testBit (d + j))

private def pStrictMaxAtS {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < N) && decide (∃ p < N, pStrictMax x b p = true)

private def pMaxTerm {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ s < N, pStrictMax x s b = true)

private def pLeB (B : ℕ) {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N) &&
    (decide (c - b < 2 * (B.size + 1)) ||
      (decide (c - b = 2 * (B.size + 1)) &&
        (pEqB B x b c || decide (∃ i < B.size, pLtBAt B x b c i = true))))

private def pUniqueMax {N : ℕ} (x : BitString N) : Bool :=
  decide (∃ s < N, pStrictMaxAtS x s = true)

private def pValidCore {N : ℕ} (x : BitString N) : Bool :=
  pValidPrefix x && (decide (0 < N) && pIsTerm x (N - 1)) && pTwoOrMore x && !pAnyBad x &&
    pUniqueMax x

private def pBadFrameB (B : ℕ) {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N) && pIsFrame x b c && !pLeB B x b c

private def pMaxTermCountEq {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (b < N ∧ c < N) && pMaxTerm x b && pCountEq x b c

private def pRescaledMaxHit {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ p < N, pMaxTermCountEq x p b = true)

private def pBadBAtS (B : ℕ) {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ p < N, pBadFrameB B x b p = true)

private def pShapeQ {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (2 * b + 1 < N) && pFirstFalse x (2 * b) && pCountGe x N (b + 1)

private def pRescaledLenQ {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (2 * b + 1 < N) && pFirstFalse x (2 * b) && pCountGe x N (b / 17 + 1)

private def pRescaledBitQ {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (2 * b + 1 < N) && pFirstFalse x (2 * b) && pCountGe x N (b / 17 + 1) &&
    if b % 17 = 7 then pRescaledMaxHit x (b / 17) else decide (delimit2BitNat (b % 17) = 1)

private def pBoundedBitCell {N : ℕ} (x : BitString N) (a b c d : ℕ) : Bool :=
  decide (2 * a + 1 ≤ b ∧ b < c ∧ c < N ∧ d < N ∧
    2 * (b - (2 * a + 1)) + 3 * d ≤ a ∧
    a < 2 * (b - (2 * a + 1)) + 3 * d + 2 * (c - b + 1) + 3) &&
    pIsFrame x b c && pCountEq x b d &&
    let off := a - (2 * (b - (2 * a + 1)) + 3 * d)
    if off < 2 * (c - b + 1) then (if off % 2 = 1 then xBit x (b + off / 2) else true)
    else if off < 2 * (c - b + 1) + 2 then true else false

private def pAnyBadB (B : ℕ) {N : ℕ} (x : BitString N) : Bool :=
  decide (∃ s < N, pBadBAtS B x s = true)

private def pBoundedLenQ {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (2 * b + 1 < N) && pFirstFalse x (2 * b) &&
    decide (b < 2 * (N - (2 * b + 1)) + 3 * ∑ j ∈ Finset.range N, (pIsTerm x j).toNat)

private def pInitCell {N : ℕ} (x : BitString N) (a b c : ℕ) : Bool :=
  decide (2 * a + 1 < N ∧ b < N ∧ 2 ≤ b ∧ c < 2 ∧ a < b * (2 * b.size + 11)) &&
    pFirstFalse x (2 * a) && pCountEq x N b && (if c = 0 then true else initBitAt b a)

private def evalL (q : MaxTCQuery) (l N : ℕ) (x : BitString N) (a b c d : ℕ) : Bool :=
  match l with
  | 0 => if a = 0 then true else if a = 1 then false else if a = 2 ∧ b < N then !xBit x b else false
  | 1 =>
    if a = 0 ∧ b < N then pFirstFalse x b
    else if a = 1 ∧ b < c ∧ c < N ∧ (c - b) % 2 = 1 then pTermSpan x b c
    else if a = 2 ∧ b < N ∧ c < N ∧ b + d < N ∧ c + d < N then xBit x (b + d) && xBit x (c + d)
    else if a = 3 ∧ b < N ∧ c < N ∧ b + d < N ∧ c + d < N then
      !xBit x (b + d) && !xBit x (c + d)
    else false
  | 2 => if a = 0 ∧ b < N then pIsTerm x b else if a = 1 ∧ b < N ∧ c < N ∧ d < N then
      pEqBit x b c d else if a = 2 then pValidPrefix x else false
  | 3 =>
    if a = 0 ∧ b < N then !pIsTerm x b else if a = 1 ∧ 1 ≤ b ∧ b < N then pIsStart x b
    else if a = 2 then pTwoOrMore x else if a = 3 ∧ b ≤ N ∧ c ≤ N then pCountGe x b c else false
  | 4 =>
    if a = 0 ∧ 1 ≤ b ∧ b < c ∧ c < N then pIsFrame x b c
    else if a = 1 ∧ b ≤ N ∧ c ≤ N then !pCountGe x b c
    else if a = 2 ∧ 1 ≤ b ∧ b + 4 ≤ c ∧ c < N ∧ (c - b) % 2 = 0 then pGoodData x b c else false
  | 5 => pWinsAt x a b c d
  | 6 =>
    if a = 0 ∧ b < N ∧ 1 ≤ c ∧ c < d ∧ d < N ∧ b ≠ c ∧ b + (d - c) < N then
      pSameLenBeats x b c d
    else if a = 1 ∧ 1 ≤ b ∧ b < c ∧ c < N then !pIsFrame x b c
    else if a = 2 ∧ 1 ≤ b ∧ b < c ∧ c < N then !pGoodData x b c
    else if a = 3 ∧ b < N then pLenExists x b else false
  | 7 =>
    if a = 0 ∧ 1 ≤ b ∧ b ≤ c ∧ c < N then pBadFrame x b c
    else if a = 1 ∧ b ≤ N then pLenGe x b
    else if a = 2 ∧ b < N ∧ 1 ≤ c ∧ c < d ∧ d < N then pBeatsOrNotFrame x b c d
    else if a = 3 ∧ b ≤ N ∧ c < N then pCountEq x b c else false
  | 8 =>
    if a = 0 ∧ b < N then pBadAtS x b else if a = 1 ∧ b ≤ N then !pLenGe x b
    else if a = 2 ∧ 1 ≤ b ∧ b < c ∧ c < N then pAllSameLenBeats x b c
    else if a = 3 ∧ 1 ≤ b ∧ b < c ∧ c < N then
      match q.bound? with | some B => pEqB B x b c | none => false
    else false
  | 9 =>
    if a = 0 then pAnyBad x else if a = 1 ∧ 1 ≤ b ∧ b < c ∧ c < N then pStrictMax x b c
    else if a = 2 ∧ 1 ≤ b ∧ b < c ∧ c < N then
      match q.bound? with | some B => pLtBAt B x b c d | none => false
    else false
  | 10 =>
    if a = 0 then !pAnyBad x else if a = 1 ∧ 1 ≤ b ∧ b < N then pStrictMaxAtS x b
    else if a = 2 ∧ b < N then pMaxTerm x b
    else if a = 3 ∧ 1 ≤ b ∧ b < c ∧ c < N then
      match q.bound? with | some B => pLeB B x b c | none => false
    else false
  | 11 =>
    if a = 0 then pUniqueMax x else if a = 1 ∧ 1 ≤ b ∧ b < c ∧ c < N then
      match q.bound? with | some B => !pLeB B x b c | none => true
    else if a = 2 ∧ b < N ∧ c < N then pMaxTermCountEq x b c else false
  | 12 =>
    if a = 0 then pValidCore x else if a = 1 ∧ 1 ≤ b ∧ b < c ∧ c < N then
      match q.bound? with | some B => pBadFrameB B x b c | none => pIsFrame x b c
    else if a = 2 ∧ b < N then pRescaledMaxHit x b else false
  | 13 =>
    if a = 0 ∧ b < N then
      match q.bound? with
      | some B => pBadBAtS B x b
      | none => decide (∃ p < N, pIsFrame x b p = true)
    else if a = 1 ∧ 2 * b + 1 < N then pShapeQ x b
    else if a = 2 ∧ 2 * b + 1 < N then pRescaledLenQ x b
    else if a = 3 ∧ 2 * b + 1 < N then pRescaledBitQ x b else false
  | 14 => pBoundedBitCell x a b c d
  | 15 =>
    if a = 0 then
      match q.bound? with
      | some B => pAnyBadB B x
      | none => decide (∃ s < N, ∃ p < N, pIsFrame x s p = true)
    else if a = 1 then decide (∃ k < N, pShapeQ x k = true)
    else if a = 2 then decide (∃ k < N, pRescaledLenQ x k = true)
    else if a = 3 then decide (∃ k < N, pRescaledBitQ x k = true) else false
  | 16 =>
    if a = 0 then
      match q.bound? with
      | some B => !pAnyBadB B x
      | none => !decide (∃ s < N, ∃ p < N, pIsFrame x s p = true)
    else if a = 1 ∧ b < N ∧ c < N ∧ d < N then decide (∃ t < N, pBoundedBitCell x b c d t = true)
    else if a = 2 ∧ 2 * b + 1 < N then pBoundedLenQ x b
    else if a = 3 then pInitCell x b c d else false
  | 17 =>
    if a = 0 then
      pValidCore x &&
        match q.bound? with
        | some B => !pAnyBadB B x
        | none => !decide (∃ s < N, ∃ p < N, pIsFrame x s p = true)
    else if a = 1 ∧ b < N ∧ c < N then
      decide (∃ p < N, decide (∃ t < N, pBoundedBitCell x b c p t = true) = true)
    else if a = 2 then decide (∃ k < N, pBoundedLenQ x k = true)
    else if a = 3 ∧ b < N ∧ d < 2 then decide (∃ m < N, pInitCell x b m d = true) else false
  | 18 =>
    if a = 0 ∧ b < N then
      decide (∃ s < N, decide (∃ p < N,
        decide (∃ t < N, pBoundedBitCell x b s p t = true) = true) = true)
    else if a = 1 ∧ b < 2 then
      decide (∃ k < N, 2 * k + 1 < N ∧ decide (∃ m < N, pInitCell x k m b = true) = true)
    else false
  | 19 =>
    if a = 0 ∧ 2 * b + 1 < N then
      pFirstFalse x (2 * b) &&
        decide (∃ s < N, decide (∃ p < N,
          decide (∃ t < N, pBoundedBitCell x b s p t = true) = true) = true)
    else false
  | 20 =>
    if a = 0 then
      decide (∃ k < N, 2 * k + 1 < N ∧ pFirstFalse x (2 * k) = true ∧
        decide (∃ s < N, decide (∃ p < N,
          decide (∃ t < N, pBoundedBitCell x k s p t = true) = true) = true) = true)
    else false
  | _ =>
    if a = 0 then
      let validOk :=
        match q.bound? with
        | some B => pValidCore x && !pAnyBadB B x
        | none => pValidCore x
      let payOk :=
        match q with
        | .valid | .validB _ => true
        | .shape | .shapeB _ => decide (∃ k < N, pShapeQ x k = true)
        | .rescaledLen => decide (∃ k < N, pRescaledLenQ x k = true)
        | .rescaledBit => decide (∃ k < N, pRescaledBitQ x k = true)
        | .boundedLen _ => decide (∃ k < N, pBoundedLenQ x k = true)
        | .boundedBit _ =>
          decide (∃ k < N, 2 * k + 1 < N ∧ pFirstFalse x (2 * k) = true ∧
            decide (∃ s < N, decide (∃ p < N,
              decide (∃ t < N, pBoundedBitCell x k s p t = true) = true) = true) = true)
        | .initLen | .initLenB _ =>
          decide (∃ k < N, 2 * k + 1 < N ∧ decide (∃ m < N, pInitCell x k m 0 = true) = true)
        | .initBit | .initBitB _ =>
          decide (∃ k < N, 2 * k + 1 < N ∧ decide (∃ m < N, pInitCell x k m 1 = true) = true)
      validOk && payOk
    else false

private def maxVal (q : MaxTCQuery) (N : ℕ) (x : BitString N) (w : ℕ) : Bool :=
  if h : w < N then x ⟨w, h⟩
  else
    let g := w - N
    evalL q (layerIdx g N) N x (coordA g N) (coordB g N) (coordC g N) (coordD g N)

private theorem maxVal_lt {q : MaxTCQuery} {N : ℕ} {x : BitString N} {i : ℕ} (hi : i < N) :
    maxVal q N x i = xBit x i := by
  simp [maxVal, xBit, hi]

private theorem maxVal_wire4 (q : MaxTCQuery) {N l a b c d : ℕ} (x : BitString N)
    (ha : a < N + 4) (hb : b < N + 4) (hc : c < N + 4) (hd : d < N + 4) :
    maxVal q N x (wire4 N l a b c d) = evalL q l N x a b c d := by
  have hs_pos : 0 < stride4 N := stride4_pos N
  have hp : pack4 N a b c d < stride4 N := pack4_lt_stride4 ha hb hc hd
  have hu := unpack4_pack4 ha hb hc hd
  have hge : ¬ wire4 N l a b c d < N := by dsimp [wire4]; omega
  have hsub : wire4 N l a b c d - N = l * stride4 N + pack4 N a b c d := by dsimp [wire4]; omega
  have hdiv : (l * stride4 N + pack4 N a b c d) / stride4 N = l := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs_pos, Nat.div_eq_of_lt hp, Nat.zero_add]
  have hmod : (l * stride4 N + pack4 N a b c d) % stride4 N = pack4 N a b c d := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
  simp only [maxVal, hge, ↓reduceDIte, hsub, layerIdx, coordA, coordB, coordC, coordD,
    hdiv, hmod, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]

private theorem maxVal_constTrue (q : MaxTCQuery) {N : ℕ} (x : BitString N) :
    maxVal q N x (constTrueW N) = true := by
  rw [constTrueW, maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]; rfl

private theorem maxVal_constFalse (q : MaxTCQuery) {N : ℕ} (x : BitString N) :
    maxVal q N x (constFalseW N) = false := by
  rw [constFalseW, maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]; rfl

private theorem maxVal_negInput (q : MaxTCQuery) {N i : ℕ} (x : BitString N) (hi : i < N) :
    maxVal q N x (negInputW N i) = !xBit x i := by
  rw [negInputW, maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  simp [evalL, hi]

private theorem weight_countGe_split {N b c : ℕ} (hb : b ≤ N) (hc : c ≤ N) (f : ℕ → Bool) :
    BitString.weight (fun j : Fin (2 * N) =>
      if j.val < b then f j.val else if j.val < b + (N - c) then true else false) =
      (∑ j ∈ Finset.range b, (f j).toNat) + (N - c) := by
  rw [BitString.weight_eq_sum_toNat,
    Fin.sum_univ_eq_sum_range (fun k =>
      (if k < b then f k else if k < b + (N - c) then true else false).toNat)]
  have hsplit : 2 * N = b + (N - c) + (2 * N - (b + (N - c))) := by omega
  conv_lhs => rw [hsplit]
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ j ∈ Finset.range b,
      (if j < b then f j else if j < b + (N - c) then true else false).toNat =
      ∑ j ∈ Finset.range b, (f j).toNat :=
    Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
  have h2 : ∑ j ∈ Finset.range (N - c),
      (if b + j < b then f (b + j) else if b + j < b + (N - c) then true else false).toNat =
      N - c := by
    calc ∑ j ∈ Finset.range (N - c), _ = ∑ _ ∈ Finset.range (N - c), 1 :=
          Finset.sum_congr rfl fun j hj => by
            have hj' := Finset.mem_range.mp hj
            simp [show ¬ b + j < b by omega, show b + j < b + (N - c) by omega]
      _ = N - c := by simp
  have h3 : ∑ j ∈ Finset.range (2 * N - (b + (N - c))),
      (if b + (N - c) + j < b then f (b + (N - c) + j) else
        if b + (N - c) + j < b + (N - c) then true else false).toNat = 0 :=
    Finset.sum_eq_zero fun j _ => by
      simp [show ¬ b + (N - c) + j < b by omega, show ¬ b + (N - c) + j < b + (N - c) by omega]
  rw [h1, h2, h3, Nat.add_zero]

private theorem extInterpretation_gateLayer {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (op' : Unbounded.ExtOp) (hop : L.op N a b c d = op') :
    Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) =
      Unbounded.extInterpretation majority op'
        (fun j => maxVal q N x (L.wire N a b c d j.val)) := by
  change Unbounded.extInterpretation majority (L.op N a b c d)
      (fun j => maxVal q N x (L.wire N a b c d j.val)) = _
  subst hop
  rfl

private theorem evalL_gateLayer_or0 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hop : L.op N a b c d = .ac (.or 0)) :
    Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) =
      false := by
  rw [extInterpretation_gateLayer L x q (.ac (.or 0)) hop, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_or]
  exact decide_eq_false fun ⟨j, _⟩ => Nat.not_lt_zero _ j.isLt

private theorem forall_fin_three (f : Fin 3 → Bool) :
    (∀ j : Fin 3, f j = true) ↔ f 0 = true ∧ f 1 = true ∧ f 2 = true :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j => by fin_cases j <;> assumption⟩

private theorem evalL_0 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 0 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 0).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 0).2.wire N a b c d j.val)) := by
  rw [getLayer_0]
  by_cases h0 : a = 0
  · subst h0
    simp [evalL, layer0]
  by_cases h1 : a = 1
  · subst h1
    simp [evalL, layer0]
  by_cases h2 : a = 2
  · subst h2
    by_cases hbN : b < N
    · rw [extInterpretation_gateLayer layer0 x q (.ac .not) (by simp [layer0, hbN])]
      simp [evalL, layer0, hbN, maxVal_lt]
    · rw [evalL_gateLayer_or0 layer0 x q (by simp [layer0, hbN])]
      simp [evalL, hbN]
  rw [evalL_gateLayer_or0 layer0 x q (by simp [layer0, h0, h1, h2])]
  simp [evalL, h0, h1, h2]

/-- Evaluation of layer 1 at selector `a = 1` (`pTermSpan`). -/
private theorem evalL_1_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 1 N x 1 b c d = Unbounded.extInterpretation majority
      ((getLayer q 1).2.op N 1 b c d)
        (fun j => maxVal q N x ((getLayer q 1).2.wire N 1 b c d j.val)) := by
  rw [getLayer_1]
  by_cases hcond : b < c ∧ c < N ∧ (c - b) % 2 = 1
  · rcases hcond with ⟨hbc, hcN, hpar⟩
    rw [extInterpretation_gateLayer layer1 x q (.ac (.and (c - b + 1)))
        (by simp [layer1, hbc, hcN, hpar]),
      Bool.eq_iff_iff]
    simp only [evalL, layer1, show (1 = 0) ↔ False by decide, false_and, true_and,
      decide_true, hbc, hcN, hpar, ↓reduceIte, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_and, pTermSpan, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true']
    refine ⟨fun ⟨⟨hxb, hxc⟩, hbtw⟩ j => ?_, fun hj => ⟨⟨?_, ?_⟩, ?_⟩⟩
    · by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte]
        rw [maxVal_negInput q x (hbc.trans hcN), Bool.not_eq_true']
        exact hxb
      · by_cases hjc : j.val < c - b
        · simp only [hj0, hjc, ↓reduceIte]
          rw [maxVal_lt (by omega)]
          exact hbtw (b + j.val) (by omega) (by omega)
        · simp only [hj0, hjc, ↓reduceIte]
          rw [maxVal_negInput q x hcN, Bool.not_eq_true']
          exact hxc
    · have hj0 := hj ⟨0, by omega⟩
      simp only [↓reduceIte] at hj0
      rw [maxVal_negInput q x (hbc.trans hcN), Bool.not_eq_true'] at hj0
      exact hj0
    · have hjl := hj ⟨c - b, by omega⟩
      simp only [show ¬ c - b = 0 by omega, show ¬ c - b < c - b by omega, ↓reduceIte] at hjl
      rw [maxVal_negInput q x hcN, Bool.not_eq_true'] at hjl
      exact hjl
    · intro r hbr hrc
      have hjr := hj ⟨r - b, by omega⟩
      simp only [show r - b ≠ 0 by omega, show r - b < c - b by omega, ↓reduceIte,
        show b + (r - b) = r by omega] at hjr
      rwa [maxVal_lt (hbr.trans hcN)] at hjr
  · rw [evalL_gateLayer_or0 layer1 x q (by simp [layer1, hcond])]
    simp [evalL, hcond]

private theorem evalL_1 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 1 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 1).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 1).2.wire N a b c d j.val)) := by
  by_cases h1 : a = 1
  · subst h1
    exact evalL_1_a1 q x
  rw [getLayer_1]
  by_cases h0 : a = 0
  · subst h0
    by_cases hbN : b < N
    · rw [extInterpretation_gateLayer layer1 x q (.ac (.and (b + 1))) (by simp [layer1, hbN]),
        Bool.eq_iff_iff]
      simp only [evalL, layer1, true_and, hbN, decide_true, ↓reduceIte,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_and, pFirstFalse,
        Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        Fin.forall_fin_succ', Fin.val_castSucc, Fin.val_last]
      refine ⟨fun ⟨hxb, hr⟩ => ⟨fun j => ?_, ?_⟩, fun ⟨hj, hlast⟩ => ⟨?_, fun r hr => ?_⟩⟩
      · simpa [maxVal_lt (j.isLt.trans hbN)] using hr j j.isLt
      · simpa [maxVal_negInput q x hbN, Bool.not_eq_true'] using hxb
      · simpa [maxVal_negInput q x hbN, Bool.not_eq_true'] using hlast
      · simpa [hr, maxVal_lt (hr.trans hbN)] using hj ⟨r, hr⟩
    · rw [evalL_gateLayer_or0 layer1 x q (by simp [layer1, hbN])]
      simp [evalL, hbN]
  by_cases h2 : a = 2
  · subst h2
    by_cases hcond : b < N ∧ c < N ∧ b + d < N ∧ c + d < N
    · rcases hcond with ⟨hb, hc, hbd, hcd⟩
      rw [extInterpretation_gateLayer layer1 x q (.ac (.and 2))
        (by simp [layer1, hb, hc, hbd, hcd])]
      simp [evalL, layer1, hb, hc, hbd, hcd, Fin.forall_fin_two, maxVal_lt hbd, maxVal_lt hcd]
    · rw [evalL_gateLayer_or0 layer1 x q (by simp [layer1, hcond])]
      simp [evalL, hcond]
  by_cases h3 : a = 3
  · subst h3
    by_cases hcond : b < N ∧ c < N ∧ b + d < N ∧ c + d < N
    · rcases hcond with ⟨hb, hc, hbd, hcd⟩
      rw [extInterpretation_gateLayer layer1 x q (.ac (.and 2))
        (by simp [layer1, hb, hc, hbd, hcd])]
      simp [evalL, layer1, hb, hc, hbd, hcd, Fin.forall_fin_two,
        maxVal_negInput q x hbd, maxVal_negInput q x hcd]
    · rw [evalL_gateLayer_or0 layer1 x q (by simp [layer1, hcond])]
      simp [evalL, hcond]
  rw [evalL_gateLayer_or0 layer1 x q (by simp [layer1, h0, h1, h2, h3])]
  simp [evalL, h0, h1, h2, h3]

private theorem evalL_2_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 2 N x 0 b c d = Unbounded.extInterpretation majority
      ((getLayer q 2).2.op N 0 b c d)
        (fun j => maxVal q N x ((getLayer q 2).2.wire N 0 b c d j.val)) := by
  rw [getLayer_2]
  by_cases hbN : b < N
  · rw [extInterpretation_gateLayer layer2 x q (.ac (.or b)) (by simp [layer2, hbN]),
      Bool.eq_iff_iff]
    simp only [evalL, layer2, true_and, hbN, decide_true, ↓reduceIte,
      Unbounded.extInterpretation_ac, Unbounded.interpretation_or, pIsTerm, Bool.true_and,
      decide_eq_true_eq]
    refine ⟨fun ⟨r, hr, hsp⟩ => ⟨⟨r, hr⟩, ?_⟩, fun ⟨r, hr⟩ => ⟨r.val, r.isLt, ?_⟩⟩
    · have hsp' := hsp
      simp only [pTermSpan, Bool.and_eq_true, decide_eq_true_eq] at hsp'
      dsimp only
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simpa [evalL, hbN, hr, hsp'.1.1.1.2.2] using hsp
    · have hrb : r.val < b := r.isLt
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hr
      simp only [evalL, hbN, hrb, show (1 = 0) ↔ False by decide, false_and, true_and,
        ↓reduceIte] at hr
      by_cases hpar : (b - r.val) % 2 = 1
      · simpa [hpar] using hr
      · simp [hpar] at hr
  · rw [evalL_gateLayer_or0 layer2 x q (by simp [layer2, hbN])]
    simp [evalL, hbN]

private theorem evalL_2 (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) (ha : a < N + 4) (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 2 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 2).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 2).2.wire N a b c d j.val)) := by
  by_cases h0 : a = 0
  · subst h0
    exact evalL_2_a0 q x
  rw [getLayer_2]
  by_cases h1 : a = 1
  · subst h1
    by_cases hcond : b < N ∧ c < N ∧ d < N
    · rcases hcond with ⟨hbN, hcN, hdN⟩
      rw [extInterpretation_gateLayer layer2 x q (.ac (.or 2))
        (by simp [layer2, hbN, hcN, hdN])]
      simp only [evalL, layer2, show (1 = 0) ↔ False by decide, false_and, true_and,
        hbN, hcN, hdN, ↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
        pEqBit, decide_eq_true_eq, Fin.exists_fin_two, Fin.val_zero, Fin.val_one]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp only [evalL]
      by_cases hbd : b + d < N <;> by_cases hcd : c + d < N <;> simp [hbN, hcN, hbd, hcd]
      cases xBit x (b + d) <;> cases xBit x (c + d) <;> simp
    · rw [evalL_gateLayer_or0 layer2 x q (by simp [layer2, hcond])]
      simp [evalL, hcond]
  by_cases h2 : a = 2
  · subst h2
    rw [extInterpretation_gateLayer layer2 x q (.ac (.or N)) (by simp [layer2]), Bool.eq_iff_iff]
    simp only [evalL, layer2, show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide,
      false_and, ↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
      pValidPrefix, decide_eq_true_eq]
    refine ⟨fun ⟨j, hj, h2j, hff⟩ => ⟨⟨j, hj⟩, ?_⟩, fun ⟨j, hj⟩ => ⟨j.val, j.isLt, ?_⟩⟩
    · simp only [h2j, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simpa [evalL, show 2 * j < N by omega] using hff
    · have hjN : j.val < N := j.isLt
      by_cases h2j : 2 * j.val + 1 < N
      · simp only [h2j, ↓reduceIte] at hj
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hj
        exact ⟨h2j, by simpa [evalL, show 2 * j.val < N by omega] using hj⟩
      · simp [h2j, maxVal_constFalse] at hj
  rw [evalL_gateLayer_or0 layer2 x q (by simp [layer2, h0, h1, h2])]
  simp [evalL, h0, h1, h2]

/-- Evaluation of layer 3 at selector `a = 3` (`pCountGe`). -/
private theorem evalL_3_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 3 N x 3 b c d = Unbounded.extInterpretation majority
      ((getLayer q 3).2.op N 3 b c d)
        (fun j => maxVal q N x ((getLayer q 3).2.wire N 3 b c d j.val)) := by
  rw [getLayer_3]
  by_cases hcond : b ≤ N ∧ c ≤ N
  · rcases hcond with ⟨hbLe, hcLe⟩
    rw [extInterpretation_gateLayer layer3 x q (.gate (2 * N)) (by simp [layer3, hbLe, hcLe]),
      Bool.eq_iff_iff]
    simp only [evalL, layer3, show (3 = 0) ↔ False by decide, show (3 = 1) ↔ False by decide,
      show (3 = 2) ↔ False by decide, false_and, true_and, decide_eq_true_eq, hbLe, hcLe,
      ↓reduceIte]
    rw [Unbounded.extInterpretation_gate, majority_eq_true_iff]
    have hcongr : (fun j : Fin (2 * N) => maxVal q N x (if j.val < b then wire4 N 2 0 j.val 0 0
        else if j.val < b + (N - c) then constTrueW N else constFalseW N)) =
        fun j : Fin (2 * N) => if j.val < b then pIsTerm x j.val else
          if j.val < b + (N - c) then true else false := by
      funext j
      split_ifs with hjb hjbc
      · rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp [evalL, hjb.trans_le hbLe]
      · exact maxVal_constTrue q x
      · exact maxVal_constFalse q x
    rw [hcongr, weight_countGe_split hbLe hcLe]
    simp only [pCountGe, hbLe, hcLe, and_self, decide_true, Bool.true_and,
      show (2 * N + 1) / 2 = N by omega, decide_eq_true_eq]
    omega
  · rw [evalL_gateLayer_or0 layer3 x q (by simp [layer3, hcond])]
    simp [evalL, hcond]

private theorem evalL_3 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 3 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 3).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 3).2.wire N a b c d j.val)) := by
  by_cases h3 : a = 3
  · subst h3
    exact evalL_3_a3 q x
  rw [getLayer_3]
  by_cases h0 : a = 0
  · subst h0
    by_cases hbN : b < N
    · rw [extInterpretation_gateLayer layer3 x q (.ac .not) (by simp [layer3, hbN])]
      simp only [evalL, layer3, true_and, hbN, decide_true, ↓reduceIte,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_not]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, hbN]
    · rw [evalL_gateLayer_or0 layer3 x q (by simp [layer3, hbN])]
      simp [evalL, hbN]
  by_cases h1 : a = 1
  · subst h1
    by_cases hcond : 1 ≤ b ∧ b < N
    · rcases hcond with ⟨hb0, hbN⟩
      rw [extInterpretation_gateLayer layer3 x q (.ac (.or 2)) (by simp [layer3, hb0, hbN])]
      simp only [evalL, layer3, show (1 = 0) ↔ False by decide, false_and, true_and,
        decide_false, Bool.false_eq_true, decide_true, hb0, hbN, ↓reduceIte,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_or, pIsStart, Bool.true_and,
        Fin.exists_fin_two, Fin.val_zero, Fin.val_one]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, show b - 1 < N by omega]
    · rw [evalL_gateLayer_or0 layer3 x q (by simp [layer3, hcond])]
      simp [evalL, hcond]
  by_cases h2 : a = 2
  · subst h2
    rw [extInterpretation_gateLayer layer3 x q (.ac (.or (N - 1))) (by simp [layer3]),
      Bool.eq_iff_iff]
    simp only [evalL, layer3, show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide,
      false_and, ↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
      pTwoOrMore, decide_eq_true_eq]
    refine ⟨fun ⟨j, hj, ht⟩ => ⟨⟨j, hj⟩, ?_⟩, fun ⟨j, hj⟩ => ⟨j.val, j.isLt, ?_⟩⟩
    · dsimp only
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simpa [evalL, show j < N by omega] using ht
    · have hjN : j.val < N - 1 := j.isLt
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hj
      simpa [evalL, show j.val < N by omega] using hj
  rw [evalL_gateLayer_or0 layer3 x q (by simp [layer3, h0, h1, h2, h3])]
  simp [evalL, h0, h1, h2, h3]

/-- Evaluation of layer 4 at selector `a = 0` (`pIsFrame`). -/
private theorem evalL_4_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 4 N x 0 b c d = Unbounded.extInterpretation majority
      ((getLayer q 4).2.op N 0 b c d)
        (fun j => maxVal q N x ((getLayer q 4).2.wire N 0 b c d j.val)) := by
  rw [getLayer_4]
  by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N
  · rcases hcond with ⟨hb0, hbc, hcN⟩
    rw [extInterpretation_gateLayer layer4 x q (.ac (.and (c - b + 2)))
        (by simp [layer4, hb0, hbc, hcN]),
      Bool.eq_iff_iff]
    simp only [evalL, layer4, true_and, hb0, hbc, hcN, decide_true, ↓reduceIte,
      Unbounded.extInterpretation_ac, Unbounded.interpretation_and, pIsFrame, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨⟨hs, ht⟩, hnone⟩ j => ?_, fun hj => ⟨⟨?_, ?_⟩, fun r hbr hrc => ?_⟩⟩
    · by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simpa [evalL, hb0, hbc.trans hcN] using hs
      · by_cases hj1 : j.val = 1
        · simp only [hj1, one_ne_zero, ↓reduceIte]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simpa [evalL, hcN] using ht
        · have hlt : b + (j.val - 2) < N := by
            have := j.isLt
            omega
          simp only [hj0, hj1, ↓reduceIte]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simpa [evalL, hlt] using hnone (b + (j.val - 2)) (by omega) (by
            have := j.isLt
            omega)
    · have hj0 := hj ⟨0, by omega⟩
      simp only [↓reduceIte] at hj0
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hj0
      simpa [evalL, hb0, hbc.trans hcN] using hj0
    · have hj1 := hj ⟨1, by omega⟩
      simp only [one_ne_zero, ↓reduceIte] at hj1
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hj1
      simpa [evalL, hcN] using hj1
    · have hjr := hj ⟨r - b + 2, by omega⟩
      simp only [show r - b + 2 ≠ 0 by omega, show r - b + 2 ≠ 1 by omega,
        ↓reduceIte, show b + (r - b + 2 - 2) = r by omega] at hjr
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hjr
      simpa [evalL, hrc.trans hcN] using hjr
  · rw [evalL_gateLayer_or0 layer4 x q (by simp [layer4, hcond])]
    simp [evalL, hcond]

private theorem evalL_4 (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 4 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 4).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 4).2.wire N a b c d j.val)) := by
  by_cases h0 : a = 0
  · subst h0
    exact evalL_4_a0 q x
  rw [getLayer_4]
  by_cases h1 : a = 1
  · subst h1
    by_cases hcond : b ≤ N ∧ c ≤ N
    · rcases hcond with ⟨hbLe, hcLe⟩
      rw [extInterpretation_gateLayer layer4 x q (.ac .not) (by simp [layer4, hbLe, hcLe])]
      simp only [evalL, layer4, show (1 = 0) ↔ False by decide, false_and, true_and,
        hbLe, hcLe, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_not]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, hbLe, hcLe]
    · rw [evalL_gateLayer_or0 layer4 x q (by simp [layer4, hcond])]
      simp [evalL, hcond]
  by_cases h2 : a = 2
  · subst h2
    by_cases hcond : 1 ≤ b ∧ b + 4 ≤ c ∧ c < N ∧ (c - b) % 2 = 0
    · rcases hcond with ⟨hb0, hbc4, hcN, hpar⟩
      rw [extInterpretation_gateLayer layer4 x q (.ac (.and 2))
        (by simp [layer4, hb0, hbc4, hcN, hpar])]
      simp only [evalL, layer4, show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide,
        false_and, true_and, hb0, hbc4, hcN, hpar, ↓reduceIte, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_and, Fin.forall_fin_two, Fin.val_zero, Fin.val_one, one_ne_zero,
        decide_true, decide_false, Bool.false_eq_true]
      rw [maxVal_negInput q x (by omega), maxVal_lt (by omega)]
      simp [pGoodData, hb0, hbc4, hcN, hpar]
    · rw [evalL_gateLayer_or0 layer4 x q (by simp [layer4, hcond])]
      simp [evalL, hcond]
  rw [evalL_gateLayer_or0 layer4 x q (by simp [layer4, h0, h1, h2])]
  simp [evalL, h0, h1, h2]

private theorem evalL_0_4 (q : MaxTCQuery) {l N a b c d : ℕ} (hl : l ≤ 4) (x : BitString N)
    (ha : a < N + 4) (hb : b < N + 4) (hc : c < N + 4) :
    evalL q l N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q l).2.wire N a b c d j.val)) := by
  have hl_cases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  rcases hl_cases with rfl | rfl | rfl | rfl | rfl
  · exact evalL_0 q x
  · exact evalL_1 q x
  · exact evalL_2 q x ha hb hc
  · exact evalL_3 q x
  · exact evalL_4 q x hb hc

private theorem evalL_5 (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) :
    evalL q 5 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 5).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 5).2.wire N a b c d j.val)) := by
  rw [getLayer_5]
  by_cases hcond : a < N ∧ 1 ≤ b ∧ b < c ∧ c < N ∧ 3 ≤ d ∧ d < c - b ∧ d % 2 = 1 ∧ a + (c - b) < N
  · rw [extInterpretation_gateLayer layer5 x q (.ac (.and (c - b - d + 2)))
        (by simp [layer5, hcond]),
      Bool.eq_iff_iff]
    simp only [evalL, layer5, pWinsAt, hcond, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    rcases hcond with ⟨haN, hb0, hbc, hcN, hd3, hdc, hpar, hac⟩
    refine ⟨fun ⟨⟨hxa, hxb⟩, hall⟩ j => ?_, fun hj => ⟨⟨?_, ?_⟩, fun δ' hd1 hd2 hp' => ?_⟩⟩
    · by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte]
        rw [maxVal_negInput q x (by omega), Bool.not_eq_true']
        exact hxa.2
      · by_cases hj1 : j.val = 1
        · simp only [hj1, one_ne_zero, ↓reduceIte]
          rw [maxVal_lt (by omega)]
          exact hxb
        · by_cases hdl : d + (j.val - 1) < c - b
          · by_cases hpl : (d + (j.val - 1)) % 2 = 1
            · simp only [hj0, hj1, hdl, hpl, ↓reduceIte]
              rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
              simp [evalL, pEqBit, haN, hbc.trans hcN,
                show d + (j.val - 1) < N by omega, show a + (d + (j.val - 1)) < N by omega,
                show b + (d + (j.val - 1)) < N by omega, hall _ hdl (by omega) hpl]
            · simp [hj0, hj1, hdl, hpl, maxVal_constTrue]
          · simp [hj0, hj1, hdl, maxVal_constTrue]
    · have hj0 := hj ⟨0, by omega⟩
      simp only [↓reduceIte] at hj0
      rw [maxVal_negInput q x (by omega), Bool.not_eq_true'] at hj0
      simpa using hj0
    · have hj1 := hj ⟨1, by omega⟩
      simp only [one_ne_zero, ↓reduceIte] at hj1
      rwa [maxVal_lt (by omega)] at hj1
    · have hj' := hj ⟨δ' - d + 1, by omega⟩
      simp only [show δ' - d + 1 ≠ 0 by omega, show δ' - d + 1 ≠ 1 by omega,
        ↓reduceIte, show d + (δ' - d + 1 - 1) = δ' by omega, hd1, hp'] at hj'
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hj'
      simp only [evalL, pEqBit, show (1 = 0) ↔ False by decide, false_and, haN,
        hbc.trans hcN, show δ' < N by omega, show a + δ' < N by omega, show b + δ' < N by omega,
        and_self, decide_true, Bool.true_and, ↓reduceIte, decide_eq_true_eq] at hj'
      exact hj'
  · rw [evalL_gateLayer_or0 layer5 x q (by simp [layer5, hcond])]
    simp [evalL, pWinsAt, hcond]

/-- Evaluation of layer 6 at selector `a = 0` (`pSameLenBeats`). -/
private theorem evalL_6_a0 (q : MaxTCQuery) {N b c d : ℕ}
    (x : BitString N) (_ha : 0 < N + 4) (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 6 N x 0 b c d = Unbounded.extInterpretation majority
      ((getLayer q 6).2.op N 0 b c d)
        (fun j => maxVal q N x ((getLayer q 6).2.wire N 0 b c d j.val)) := by
  rw [getLayer_6]
  by_cases hcond : b < N ∧ 1 ≤ c ∧ c < d ∧ d < N ∧ b ≠ c ∧ b + (d - c) < N
  · rcases hcond with ⟨hbN, hc0, hcd, hdN, hbc, hbd⟩
    rw [extInterpretation_gateLayer layer6 x q (.ac (.or (d - c)))
        (by simp [layer6, hbN, hc0, hcd, hdN, hbc, hbd]),
      Bool.eq_iff_iff]
    simp only [evalL, layer6, true_and, hbN, hc0, hcd, hdN, hbc, hbd, decide_true,
      ↓reduceIte, ne_eq, not_false_eq_true, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_or, pSameLenBeats, Bool.true_and, decide_eq_true_eq]
    refine ⟨fun ⟨δ, hdl, h3d, hpd, hw⟩ => ⟨⟨δ, hdl⟩, ?_⟩, fun ⟨δ, hδ⟩ => ⟨δ.val, δ.isLt, ?_⟩⟩
    · have h2d : 2 < δ := by omega
      simp only [h2d, hpd, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simpa [evalL] using hw
    · have hdl : δ.val < d - c := δ.isLt
      by_cases h2d : 2 < δ.val
      · by_cases hpd : δ.val % 2 = 1
        · simp only [h2d, hpd, ↓reduceIte] at hδ
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hδ
          simpa [evalL, show 3 ≤ δ.val by omega, hpd] using hδ
        · simp [h2d, hpd, maxVal_constFalse] at hδ
      · simp [h2d, maxVal_constFalse] at hδ
  · rw [evalL_gateLayer_or0 layer6 x q (by simp [layer6, hcond])]
    simp [evalL, hcond]

private theorem evalL_6_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 6 N x 3 b c d = Unbounded.extInterpretation majority
      ((getLayer q 6).2.op N 3 b c d)
        (fun j => maxVal q N x ((getLayer q 6).2.wire N 3 b c d j.val)) := by
  rw [getLayer_6]
  by_cases hbN : b < N
  · rw [extInterpretation_gateLayer layer6 x q (.ac (.or N)) (by simp [layer6, hbN]),
      Bool.eq_iff_iff]
    simp only [evalL, layer6, show (3 = 0) ↔ False by decide, show (3 = 1) ↔ False by decide,
      show (3 = 2) ↔ False by decide, false_and, true_and, hbN, decide_true, ↓reduceIte,
      Unbounded.extInterpretation_ac, Unbounded.interpretation_or, pLenExists, Bool.true_and,
      decide_eq_true_eq]
    refine ⟨fun ⟨s, hsN, hs0, hsb, hf⟩ => ⟨⟨s, hsN⟩, ?_⟩, fun ⟨s, hs⟩ => ⟨s.val, s.isLt, ?_⟩⟩
    · have hs0' : 0 < s := by omega
      have hf' := hf
      simp only [pIsFrame, Bool.and_eq_true, decide_eq_true_eq] at hf'
      have hb0' : 0 < b := by have := hf'.1.1.1.2.1; omega
      simp only [hs0', hsb, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simpa [evalL, show 1 ≤ s by omega, hb0', hsb] using hf
    · have hsN : s.val < N := s.isLt
      by_cases hs0 : 0 < s.val
      · by_cases hsb : s.val + b < N
        · simp only [hs0, hsb, ↓reduceIte] at hs
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hs
          by_cases hb0 : 0 < b
          · simp only [evalL, true_and, show 1 ≤ s.val by omega, show s.val < s.val + b by omega,
              hsb, ↓reduceIte] at hs
            exact ⟨by omega, hsb, hs⟩
          · have hff : ¬ (1 ≤ s.val ∧ s.val < s.val + b ∧ s.val + b < N) := by omega
            simp only [evalL, true_and, hff, show (0 = 1) ↔ False by decide,
              show (0 = 2) ↔ False by decide, false_and, ↓reduceIte] at hs
            exact Bool.noConfusion hs
        · simp [hs0, hsb, maxVal_constFalse] at hs
      · simp [hs0, maxVal_constFalse] at hs
  · rw [evalL_gateLayer_or0 layer6 x q (by simp [layer6, hbN])]
    simp [evalL, hbN]

private theorem evalL_6 (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) (ha : a < N + 4) (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 6 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 6).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 6).2.wire N a b c d j.val)) := by
  by_cases h0 : a = 0
  · subst h0
    exact evalL_6_a0 q x ha hb hc
  by_cases h3 : a = 3
  · subst h3
    exact evalL_6_a3 q x
  rw [getLayer_6]
  by_cases h1 : a = 1
  · subst h1
    by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N
    · rcases hcond with ⟨hb0, hbc, hcN⟩
      rw [extInterpretation_gateLayer layer6 x q (.ac .not) (by simp [layer6, hb0, hbc, hcN])]
      simp only [evalL, layer6, show (1 = 0) ↔ False by decide, false_and, true_and,
        hb0, hbc, hcN, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_not]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, hb0, hbc, hcN]
    · rw [evalL_gateLayer_or0 layer6 x q (by simp [layer6, hcond])]
      simp [evalL, hcond]
  by_cases h2 : a = 2
  · subst h2
    by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N
    · rcases hcond with ⟨hb0, hbc, hcN⟩
      rw [extInterpretation_gateLayer layer6 x q (.ac .not) (by simp [layer6, hb0, hbc, hcN])]
      simp only [evalL, layer6, show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide,
        false_and, true_and, hb0, hbc, hcN, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_not]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      by_cases hbc4 : b + 4 ≤ c ∧ (c - b) % 2 = 0
      · simp [evalL, hb0, hbc, hcN, hbc4]
      · simp [evalL, pGoodData, hb0, hbc, hcN, hbc4]
    · rw [evalL_gateLayer_or0 layer6 x q (by simp [layer6, hcond])]
      simp [evalL, hcond]
  rw [evalL_gateLayer_or0 layer6 x q (by simp [layer6, h0, h1, h2, h3])]
  simp [evalL, h0, h1, h2, h3]

/-- Evaluation of layer 7 at selector `a = 2` (`pBeatsOrNotFrame`). -/
private theorem evalL_7_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 7 N x 2 b c d = Unbounded.extInterpretation majority
      ((getLayer q 7).2.op N 2 b c d)
        (fun j => maxVal q N x ((getLayer q 7).2.wire N 2 b c d j.val)) := by
  rw [getLayer_7]
  by_cases hcond : b < N ∧ 1 ≤ c ∧ c < d ∧ d < N
  · rcases hcond with ⟨hbN, hc0, hcd, hdN⟩
    rw [extInterpretation_gateLayer layer7 x q (.ac (.or 2))
      (by simp [layer7, hbN, hc0, hcd, hdN])]
    simp only [evalL, layer7, show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide,
      false_and, true_and, decide_false, Bool.false_eq_true, hbN, hc0, hcd, hdN,
      decide_true, ↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
      pBeatsOrNotFrame, Bool.true_and, Fin.exists_fin_two, Fin.val_zero, Fin.val_one, one_ne_zero]
    by_cases hbeq : b = c
    · simp [hbeq, maxVal_constTrue]
    · by_cases hbzero : b = 0
      · simp [hbzero, maxVal_constTrue]
      · by_cases hbd : b + (d - c) < N
        · simp only [hbeq, hbzero, hbd, decide_false, Bool.false_eq_true, decide_true, ↓reduceIte]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
            maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp [evalL, hbN, hc0, hcd, hdN, hbeq, hbd, show 1 ≤ b by omega,
            show b < b + (d - c) by omega]
        · simp [hbeq, hbzero, hbd, maxVal_constTrue, maxVal_constFalse]
  · rw [evalL_gateLayer_or0 layer7 x q (by simp [layer7, hcond])]
    simp [evalL, hcond]

/-- Evaluation of layer 7 at selector `a = 3` (`pCountEq`). -/
private theorem evalL_7_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 7 N x 3 b c d = Unbounded.extInterpretation majority
      ((getLayer q 7).2.op N 3 b c d)
        (fun j => maxVal q N x ((getLayer q 7).2.wire N 3 b c d j.val)) := by
  rw [getLayer_7]
  by_cases hcond : b ≤ N ∧ c < N
  · rcases hcond with ⟨hbLe, hcN⟩
    rw [extInterpretation_gateLayer layer7 x q (.ac (.and 2)) (by simp [layer7, hbLe, hcN]),
      Bool.eq_iff_iff]
    simp only [evalL, layer7, pCountEq, show (3 = 0) ↔ False by decide,
      show (3 = 1) ↔ False by decide, show (3 = 2) ↔ False by decide,
      show (1 = 0) ↔ False by decide, false_and, true_and, decide_false, Bool.false_eq_true,
      hbLe, hcN, decide_true, Bool.true_and, ↓reduceIte, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_and, Fin.forall_fin_two, Fin.val_zero, Fin.val_one]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
      maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp only [evalL, pCountGe, show (1 = 0) ↔ False by decide, show (3 = 0) ↔ False by decide,
      show (3 = 1) ↔ False by decide, show (3 = 2) ↔ False by decide, false_and, hbLe,
      hcN.le, show c + 1 ≤ N by omega, and_self, decide_true, Bool.true_and, ↓reduceIte,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · rw [evalL_gateLayer_or0 layer7 x q (by simp [layer7, hcond])]
    simp [evalL, hcond]

private theorem evalL_7_a0 (q : MaxTCQuery) {N b c d : ℕ}
    (x : BitString N) (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 7 N x 0 b c d = Unbounded.extInterpretation majority
      ((getLayer q 7).2.op N 0 b c d)
        (fun j => maxVal q N x ((getLayer q 7).2.wire N 0 b c d j.val)) := by
  rw [getLayer_7]
  by_cases hcond : 1 ≤ b ∧ b ≤ c ∧ c < N
  · rcases hcond with ⟨hb0, hbc, hcN⟩
    rw [extInterpretation_gateLayer layer7 x q (.ac (.and 2)) (by simp [layer7, hb0, hbc, hcN])]
    simp only [evalL, layer7, true_and, hb0, hbc, hcN, ↓reduceIte,
      Unbounded.extInterpretation_ac, Unbounded.interpretation_and, Fin.forall_fin_two,
      Fin.val_zero, Fin.val_one, one_ne_zero, decide_true, decide_false, Bool.false_eq_true]
    by_cases hlt : b < c
    · simp only [hlt, decide_true, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, pBadFrame, hb0, hlt, hlt.ne, hcN]
    · have heq : b = c := by omega
      subst heq
      simp only [lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, pBadFrame, hb0, hcN]
  · rw [evalL_gateLayer_or0 layer7 x q (by simp [layer7, hcond])]
    simp [evalL, hcond]

private theorem evalL_7 (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 7 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 7).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 7).2.wire N a b c d j.val)) := by
  by_cases h2 : a = 2
  · subst h2
    exact evalL_7_a2 q x
  by_cases h3 : a = 3
  · subst h3
    exact evalL_7_a3 q x
  by_cases h0 : a = 0
  · subst h0
    exact evalL_7_a0 q x hb hc
  rw [getLayer_7]
  by_cases h1 : a = 1
  · subst h1
    by_cases hbLe : b ≤ N
    · rw [extInterpretation_gateLayer layer7 x q (.ac (.or N)) (by simp [layer7, hbLe]),
        Bool.eq_iff_iff]
      simp only [evalL, layer7, show (1 = 0) ↔ False by decide, false_and, true_and, hbLe,
        decide_true, ↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
        pLenGe, Bool.true_and, decide_eq_true_eq]
      refine ⟨fun ⟨d', hd', hbd, hle⟩ => ⟨⟨d', hd'⟩, ?_⟩, fun ⟨d', hd'⟩ => ⟨d'.val, d'.isLt, ?_⟩⟩
      · simp only [show b < d' + 1 by omega, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simpa [evalL, hd'] using hle
      · have hdN : d'.val < N := d'.isLt
        by_cases hbd : b < d'.val + 1
        · simp only [hbd, ↓reduceIte] at hd'
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hd'
          simpa [evalL, show b ≤ d'.val by omega, hdN] using hd'
        · simp [hbd, maxVal_constFalse] at hd'
    · rw [evalL_gateLayer_or0 layer7 x q (by simp [layer7, hbLe])]
      simp [evalL, hbLe]
  rw [evalL_gateLayer_or0 layer7 x q (by simp [layer7, h0, h1, h2, h3])]
  simp [evalL, h0, h1, h2, h3]

private theorem evalL_8_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 8 N x 3 b c d = Unbounded.extInterpretation majority
      ((getLayer q 8).2.op N 3 b c d)
        (fun j => maxVal q N x ((getLayer q 8).2.wire N 3 b c d j.val)) := by
  rw [getLayer_8]
  cases hq : q.bound? with
  | none =>
    rw [evalL_gateLayer_or0 (layer8 none) x q (by simp [layer8])]
    simp [evalL, hq]
  | some B =>
    by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N ∧ c - b = 2 * (B.size + 1)
    · rcases hcond with ⟨hb0, hbc, hcN, hlen⟩
      rw [extInterpretation_gateLayer (layer8 (some B)) x q (.ac (.and B.size))
          (by simp [layer8, hb0, hbc, hcN, hlen]),
        Bool.eq_iff_iff]
      simp only [evalL, layer8, hq, show (3 = 0) ↔ False by decide,
        show (3 = 1) ↔ False by decide, show (3 = 2) ↔ False by decide, false_and, true_and,
        hb0, hbc, hcN, hlen, decide_true, ↓reduceIte, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_and, pEqB, Bool.true_and, decide_eq_true_eq]
      refine ⟨fun h j => ?_, fun h j hj => ?_⟩
      · have hlt : b + 3 + 2 * j.val < N := by
          have := j.isLt
          omega
        have hbj := h j.val j.isLt
        by_cases hbit : B.testBit j.val = true
        · simp [hbit, maxVal_lt hlt, hbj]
        · simp [hbit, maxVal_negInput q x hlt, hbj]
      · have hj' := h ⟨j, hj⟩
        have hlt : b + 3 + 2 * j < N := by omega
        by_cases hbit : B.testBit j = true <;>
          simp [hbit, maxVal_lt hlt, maxVal_negInput q x hlt] at hj' <;>
          simp [hbit, hj']
    · by_cases hbc : 1 ≤ b ∧ b < c ∧ c < N
      · rcases hbc with ⟨hb0, hbc, hcN⟩
        have hne : c - b ≠ 2 * (B.size + 1) := fun h => hcond ⟨hb0, hbc, hcN, h⟩
        rw [evalL_gateLayer_or0 (layer8 (some B)) x q (by simp [layer8, hb0, hbc, hcN, hne])]
        simp [evalL, hq, hb0, hbc, hcN, hne, pEqB]
      · rw [evalL_gateLayer_or0 (layer8 (some B)) x q (by simp [layer8, hbc])]
        simp [evalL, hbc]

private theorem evalL_8_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 8 N x 2 b c d = Unbounded.extInterpretation majority
      ((getLayer q 8).2.op N 2 b c d)
        (fun j => maxVal q N x ((getLayer q 8).2.wire N 2 b c d j.val)) := by
  rw [getLayer_8]
  by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N
  · rcases hcond with ⟨hb0, hbc, hcN⟩
    rw [extInterpretation_gateLayer (layer8 q.bound?) x q (.ac (.and N))
        (by simp [layer8, hb0, hbc, hcN]),
      Bool.eq_iff_iff]
    simp only [evalL, layer8, show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide,
      false_and, true_and, hb0, hbc, hcN, decide_true, ↓reduceIte,
      Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
      pAllSameLenBeats, Bool.true_and, decide_eq_true_eq]
    refine ⟨fun h s' => ?_, fun h s' hs' => ?_⟩
    · have hs'N : s'.val < N := s'.isLt
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simpa [evalL, hs'N, hb0, hbc, hcN] using h s'.val hs'N
    · have hs := h ⟨s', hs'⟩
      dsimp only at hs
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hs
      simpa [evalL, hs', hb0, hbc, hcN] using hs
  · rw [evalL_gateLayer_or0 (layer8 q.bound?) x q (by simp [layer8, hcond])]
    simp [evalL, hcond]

private theorem evalL_8_a0 (q : MaxTCQuery) {N b c d : ℕ}
    (x : BitString N) (hb : b < N + 4) :
    evalL q 8 N x 0 b c d = Unbounded.extInterpretation majority
      ((getLayer q 8).2.op N 0 b c d)
        (fun j => maxVal q N x ((getLayer q 8).2.wire N 0 b c d j.val)) := by
  rw [getLayer_8]
  by_cases hbN : b < N
  · rw [extInterpretation_gateLayer (layer8 q.bound?) x q (.ac (.or N)) (by simp [layer8, hbN]),
      Bool.eq_iff_iff]
    simp only [evalL, layer8, true_and, hbN, decide_true, ↓reduceIte,
      Unbounded.extInterpretation_ac, Unbounded.interpretation_or, pBadAtS, Bool.true_and,
      decide_eq_true_eq]
    refine ⟨fun ⟨p, hp, hbf⟩ => ⟨⟨p, hp⟩, ?_⟩, fun ⟨p, hp⟩ => ⟨p.val, p.isLt, ?_⟩⟩
    · have hbf' := hbf
      dsimp only
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      by_cases hbp : b = p
      · simp only [pBadFrame, hbp, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbf'
        simpa [evalL, hbp, hbf'.1.1, hp] using hbf
      · simp only [pBadFrame, hbp, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbf'
        simpa [evalL, hbf'.1.1.1, hbf'.1.1.2.1.le, hp] using hbf
    · have hpN : p.val < N := p.isLt
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hp
      by_cases hbp : 1 ≤ b ∧ b ≤ p.val
      · simpa [evalL, hbp.1, hbp.2, hpN] using hp
      · simp only [evalL, true_and, show (0 = 1) ↔ False by decide,
          show (0 = 2) ↔ False by decide, show (0 = 3) ↔ False by decide, false_and,
          show ¬ (1 ≤ b ∧ b ≤ p.val ∧ p.val < N) by omega, ↓reduceIte] at hp
        exact Bool.noConfusion hp
  · rw [evalL_gateLayer_or0 (layer8 q.bound?) x q (by simp [layer8, hbN])]
    simp [evalL, hbN]

private theorem evalL_8 (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) (hb : b < N + 4) (_hc : c < N + 4) :
    evalL q 8 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 8).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 8).2.wire N a b c d j.val)) := by
  by_cases h2 : a = 2
  · subst h2
    exact evalL_8_a2 q x
  by_cases h3 : a = 3
  · subst h3
    exact evalL_8_a3 q x
  by_cases h0 : a = 0
  · subst h0
    exact evalL_8_a0 q x hb
  rw [getLayer_8]
  by_cases h1 : a = 1
  · subst h1
    by_cases hbLe : b ≤ N
    · rw [extInterpretation_gateLayer (layer8 q.bound?) x q (.ac .not) (by simp [layer8, hbLe])]
      simp only [evalL, layer8, show (1 = 0) ↔ False by decide, false_and, true_and, hbLe,
        decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_not]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, hbLe]
    · rw [evalL_gateLayer_or0 (layer8 q.bound?) x q (by simp [layer8, hbLe])]
      simp [evalL, hbLe]
  rw [evalL_gateLayer_or0 (layer8 q.bound?) x q (by simp [layer8, h0, h1, h2, h3])]
  simp [evalL, h0, h1, h2, h3]

private theorem evalL_9_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 9 N x 2 b c d = Unbounded.extInterpretation majority
      ((getLayer q 9).2.op N 2 b c d)
        (fun j => maxVal q N x ((getLayer q 9).2.wire N 2 b c d j.val)) := by
  rw [getLayer_9]
  cases hq : q.bound? with
  | none =>
    rw [evalL_gateLayer_or0 (layer9 none) x q (by simp [layer9])]
    simp [evalL, hq]
  | some B =>
    by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N ∧ c - b = 2 * (B.size + 1) ∧
        d < B.size ∧ B.testBit d = true
    · rcases hcond with ⟨hb0, hbc, hcN, hlen, hd, hbit⟩
      rw [extInterpretation_gateLayer (layer9 (some B)) x q (.ac (.and (B.size - d)))
          (by simp [layer9, hb0, hbc, hcN, hlen, hd, hbit]),
        Bool.eq_iff_iff]
      simp only [evalL, layer9, hq, show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide,
        false_and, hb0, hbc, hcN, hlen, hd, hbit, and_self, ↓reduceIte,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_and, pLtBAt,
        decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      refine ⟨fun ⟨hxd, hall⟩ j => ?_, fun hj => ⟨?_, fun j hj1 hj2 => ?_⟩⟩
      · by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte]
          rw [maxVal_negInput q x (by omega), Bool.not_eq_true']
          exact hxd
        · have hlt : b + 3 + 2 * (d + j.val) < N := by
            have := j.isLt
            omega
          have hjv := hall j.val (by omega) (by omega)
          by_cases hbit' : B.testBit (d + j.val) = true
          · simp [hj0, hbit', maxVal_lt hlt, hjv]
          · simp [hj0, hbit', maxVal_negInput q x hlt, hjv]
      · have hj0 := hj ⟨0, by omega⟩
        simp only [↓reduceIte] at hj0
        rw [maxVal_negInput q x (by omega), Bool.not_eq_true'] at hj0
        exact hj0
      · have hj' := hj ⟨j, by omega⟩
        have hlt : b + 3 + 2 * (d + j) < N := by omega
        by_cases hbit' : B.testBit (d + j) = true <;>
          simp [show j ≠ 0 by omega, hbit', maxVal_lt hlt,
            maxVal_negInput q x hlt] at hj' <;> simp [hbit', hj']
    · by_cases hpre : 1 ≤ b ∧ b < c ∧ c < N
      · rcases hpre with ⟨hb0, hbc, hcN⟩
        have hne : ¬ (c - b = 2 * (B.size + 1) ∧ d < B.size ∧ B.testBit d = true) :=
          fun h => hcond ⟨hb0, hbc, hcN, h⟩
        have hlhs : pLtBAt B x b c d = false := by
          refine Bool.eq_false_iff.mpr fun ht => hcond ?_
          simp only [pLtBAt, Bool.and_eq_true, decide_eq_true_eq] at ht
          exact ht.1.1
        rw [evalL_gateLayer_or0 (layer9 (some B)) x q (by simp [layer9, hb0, hbc, hcN, hne])]
        simp [evalL, hq, hb0, hbc, hcN, hlhs]
      · rw [evalL_gateLayer_or0 (layer9 (some B)) x q (by simp [layer9, hpre])]
        simp [evalL, hpre]

private theorem evalL_9 (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) :
    evalL q 9 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 9).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 9).2.wire N a b c d j.val)) := by
  by_cases h2 : a = 2
  · subst h2
    exact evalL_9_a2 q x
  rw [getLayer_9]
  by_cases h0 : a = 0
  · subst h0
    rw [extInterpretation_gateLayer (layer9 q.bound?) x q (.ac (.or N)) (by simp [layer9]),
      Bool.eq_iff_iff]
    simp only [evalL, layer9, ↓reduceIte, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_or, pAnyBad, decide_eq_true_eq]
    refine ⟨fun ⟨s, hs, hbs⟩ => ⟨⟨s, hs⟩, ?_⟩, fun ⟨s, hs⟩ => ⟨s.val, s.isLt, ?_⟩⟩
    · dsimp only
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simpa [evalL, hs] using hbs
    · have hsN : s.val < N := s.isLt
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hs
      simpa [evalL, hsN] using hs
  by_cases h1 : a = 1
  · subst h1
    by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N
    · rcases hcond with ⟨hb0, hbc, hcN⟩
      rw [extInterpretation_gateLayer (layer9 q.bound?) x q (.ac (.and 3))
          (by simp [layer9, hb0, hbc, hcN]),
        Bool.eq_iff_iff]
      simp only [evalL, layer9, pStrictMax, show (1 = 0) ↔ False by decide, true_and,
        hb0, hbc, hcN, ↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
        forall_fin_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, one_ne_zero,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, hb0, hbc, hcN, show c - b + 1 ≤ N by omega, and_assoc]
    · rw [evalL_gateLayer_or0 (layer9 q.bound?) x q (by simp [layer9, hcond])]
      simp [evalL, hcond]
  rw [evalL_gateLayer_or0 (layer9 q.bound?) x q (by simp [layer9, h0, h1, h2])]
  simp [evalL, h0, h1, h2]

private theorem evalL_5_9 (q : MaxTCQuery) {l N a b c d : ℕ} (hl5 : 5 ≤ l) (hl9 : l ≤ 9)
    (x : BitString N) (ha : a < N + 4) (hb : b < N + 4) (hc : c < N + 4) :
    evalL q l N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q l).2.wire N a b c d j.val)) := by
  have hl_cases : l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 := by omega
  rcases hl_cases with rfl | rfl | rfl | rfl | rfl
  · exact evalL_5 q x
  · exact evalL_6 q x ha hb hc
  · exact evalL_7 q x hb hc
  · exact evalL_8 q x hb hc
  · exact evalL_9 q x

private theorem evalL_10_a3 (q : MaxTCQuery) {N b c d : ℕ}
    (x : BitString N) (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 10 N x 3 b c d = Unbounded.extInterpretation majority
      ((getLayer q 10).2.op N 3 b c d)
        (fun j => maxVal q N x ((getLayer q 10).2.wire N 3 b c d j.val)) := by
  rw [getLayer_10]
  cases hq : q.bound? with
  | none =>
    rw [evalL_gateLayer_or0 (layer10 none) x q (by simp [layer10])]
    simp [evalL, hq]
  | some B =>
    by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N
    · rcases hcond with ⟨hb0, hbc, hcN⟩
      by_cases hlt : c - b < 2 * (B.size + 1)
      · rw [extInterpretation_gateLayer (layer10 (some B)) x q (.ac (.and 0))
          (by simp [layer10, hb0, hbc, hcN, hlt])]
        simp [evalL, layer10, hq, hb0, hbc, hcN, hlt, pLeB]
      · by_cases heq : c - b = 2 * (B.size + 1)
        · rw [extInterpretation_gateLayer (layer10 (some B)) x q (.ac (.or (B.size + 1)))
              (by simp [layer10, hb0, hbc, hcN, heq]),
            Bool.eq_iff_iff]
          simp only [evalL, layer10, hq, show (3 = 0) ↔ False by decide,
            show (3 = 1) ↔ False by decide, show (3 = 2) ↔ False by decide, false_and, true_and,
            hb0, hbc, hcN, heq, lt_irrefl (2 * (B.size + 1)), ↓reduceIte, pLeB, decide_false,
            Bool.false_or, decide_true, Bool.true_and, Unbounded.extInterpretation_ac,
            Unbounded.interpretation_or, decide_eq_true_eq, Bool.or_eq_true]
          refine ⟨?_, ?_⟩
          · rintro (heqb | ⟨i, hi, hltb⟩)
            · refine ⟨⟨B.size, by omega⟩, ?_⟩
              simp only [↓reduceIte]
              rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
              simpa [evalL, hq, hb0, hbc, hcN] using heqb
            · refine ⟨⟨i, by omega⟩, ?_⟩
              simp only [show i ≠ B.size by omega, ↓reduceIte]
              rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
              simpa [evalL, hq, hb0, hbc, hcN] using hltb
          · rintro ⟨j, hj⟩
            by_cases hjB : j.val = B.size
            · left
              simp only [hjB, ↓reduceIte] at hj
              rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hj
              simpa [evalL, hq, hb0, hbc, hcN] using hj
            · right
              have hjlt : j.val < B.size + 1 := j.isLt
              refine ⟨j.val, by omega, ?_⟩
              simp only [hjB, ↓reduceIte] at hj
              rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hj
              simpa [evalL, hq, hb0, hbc, hcN] using hj
        · rw [evalL_gateLayer_or0 (layer10 (some B)) x q
            (by simp [layer10, hb0, hbc, hcN, hlt, heq])]
          simp [evalL, hq, hb0, hbc, hcN, hlt, heq, pLeB]
    · rw [evalL_gateLayer_or0 (layer10 (some B)) x q (by simp [layer10, hcond])]
      simp [evalL, hcond]

private theorem evalL_10_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 10 N x 2 b c d = Unbounded.extInterpretation majority
      ((getLayer q 10).2.op N 2 b c d)
        (fun j => maxVal q N x ((getLayer q 10).2.wire N 2 b c d j.val)) := by
  rw [getLayer_10]
  by_cases hbN : b < N
  · rw [extInterpretation_gateLayer (layer10 q.bound?) x q (.ac (.or N)) (by simp [layer10, hbN]),
      Bool.eq_iff_iff]
    simp only [evalL, layer10, pMaxTerm, show (2 = 0) ↔ False by decide,
      show (2 = 1) ↔ False by decide, false_and, true_and, hbN, decide_true, Bool.true_and,
      ↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
      decide_eq_true_eq]
    refine ⟨fun ⟨s, hs, hsm⟩ => ⟨⟨s, hs⟩, ?_⟩, fun ⟨s, hs⟩ => ⟨s.val, s.isLt, ?_⟩⟩
    · have hsm' := hsm
      simp only [pStrictMax, Bool.and_eq_true, decide_eq_true_eq] at hsm'
      dsimp only
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simpa [evalL, hsm'.1.1.1.1, hsm'.1.1.1.2.1, hbN] using hsm
    · have hsN : s.val < N := s.isLt
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hs
      by_cases hsb : 1 ≤ s.val ∧ s.val < b
      · simp only [evalL, show (1 = 0) ↔ False by decide, true_and, hsb.1, hsb.2, hbN,
          ↓reduceIte] at hs
        exact hs
      · have hff : ¬ (1 ≤ s.val ∧ s.val < b ∧ b < N) := fun h => hsb ⟨h.1, h.2.1⟩
        simp only [evalL, show (1 = 0) ↔ False by decide, show (1 = 2) ↔ False by decide,
          true_and, hff, false_and, ↓reduceIte] at hs
        exact Bool.noConfusion hs
  · rw [evalL_gateLayer_or0 (layer10 q.bound?) x q (by simp [layer10, hbN])]
    simp [evalL, hbN]

private theorem evalL_10 (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 10 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 10).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 10).2.wire N a b c d j.val)) := by
  by_cases h2 : a = 2
  · subst h2
    exact evalL_10_a2 q x
  by_cases h3 : a = 3
  · subst h3
    exact evalL_10_a3 q x hb hc
  rw [getLayer_10]
  by_cases h0 : a = 0
  · subst h0
    rw [extInterpretation_gateLayer (layer10 q.bound?) x q (.ac .not) (by simp [layer10])]
    simp only [evalL, layer10, decide_true, ↓reduceIte, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_not]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL]
  by_cases h1 : a = 1
  · subst h1
    by_cases hcond : 1 ≤ b ∧ b < N
    · rcases hcond with ⟨hb0, hbN⟩
      rw [extInterpretation_gateLayer (layer10 q.bound?) x q (.ac (.or N))
          (by simp [layer10, hb0, hbN]),
        Bool.eq_iff_iff]
      simp only [evalL, layer10, pStrictMaxAtS, show (1 = 0) ↔ False by decide,
        true_and, hb0, hbN, decide_true, Bool.true_and, ↓reduceIte,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_or, decide_eq_true_eq]
      refine ⟨fun ⟨p, hp, hsm⟩ => ⟨⟨p, hp⟩, ?_⟩, fun ⟨p, hp⟩ => ⟨p.val, p.isLt, ?_⟩⟩
      · have hsm' := hsm
        simp only [pStrictMax, Bool.and_eq_true, decide_eq_true_eq] at hsm'
        dsimp only
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simpa [evalL, hb0, hp, hsm'.1.1.1.2.1] using hsm
      · have hpN : p.val < N := p.isLt
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hp
        by_cases hbp : b < p.val
        · simp only [evalL, show (1 = 0) ↔ False by decide, true_and, hb0, hbp, hpN,
            ↓reduceIte] at hp
          exact hp
        · have hff : ¬ (1 ≤ b ∧ b < p.val ∧ p.val < N) := fun h => hbp h.2.1
          simp only [evalL, show (1 = 0) ↔ False by decide, show (1 = 2) ↔ False by decide,
            true_and, hff, false_and, ↓reduceIte] at hp
          exact Bool.noConfusion hp
    · rw [evalL_gateLayer_or0 (layer10 q.bound?) x q (by simp [layer10, hcond])]
      simp [evalL, hcond]
  rw [evalL_gateLayer_or0 (layer10 q.bound?) x q (by simp [layer10, h0, h1, h2, h3])]
  simp [evalL, h0, h1, h2, h3]

private theorem evalL_11 (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 11 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 11).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 11).2.wire N a b c d j.val)) := by
  rw [getLayer_11]
  by_cases h0 : a = 0
  · subst h0
    rw [extInterpretation_gateLayer layer11 x q (.ac (.or N)) (by simp [layer11]), Bool.eq_iff_iff]
    simp only [evalL, layer11, pUniqueMax, ↓reduceIte,
      Unbounded.extInterpretation_ac, Unbounded.interpretation_or, decide_eq_true_eq]
    refine ⟨fun ⟨s, hs, hsm⟩ => ⟨⟨s, hs⟩, ?_⟩, fun ⟨s, hs⟩ => ⟨s.val, s.isLt, ?_⟩⟩
    · have hsm' := hsm
      simp only [pStrictMaxAtS, Bool.and_eq_true, decide_eq_true_eq] at hsm'
      dsimp only
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simpa [evalL, hsm'.1.1, hs] using hsm
    · have hsN : s.val < N := s.isLt
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hs
      by_cases hs0 : 1 ≤ s.val
      · simp only [evalL, show (1 = 0) ↔ False by decide, true_and, hs0, hsN, ↓reduceIte] at hs
        exact hs
      · have hff : ¬ (1 ≤ s.val ∧ s.val < N) := fun h => hs0 h.1
        simp only [evalL, show (1 = 0) ↔ False by decide, show (1 = 2) ↔ False by decide,
          show (1 = 3) ↔ False by decide, true_and, hff, false_and, ↓reduceIte] at hs
        exact Bool.noConfusion hs
  by_cases h1 : a = 1
  · subst h1
    by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N
    · rcases hcond with ⟨hb0, hbc, hcN⟩
      rw [extInterpretation_gateLayer layer11 x q (.ac .not) (by simp [layer11, hb0, hbc, hcN])]
      simp only [evalL, layer11, show (1 = 0) ↔ False by decide, true_and, hb0, hbc,
        hcN, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_not]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      cases hq : q.bound? <;> simp [evalL, hq, hb0, hbc, hcN]
    · rw [evalL_gateLayer_or0 layer11 x q (by simp [layer11, hcond])]
      simp [evalL, hcond]
  by_cases h2 : a = 2
  · subst h2
    by_cases hcond : b < N ∧ c < N
    · rcases hcond with ⟨hbN, hcN⟩
      rw [extInterpretation_gateLayer layer11 x q (.ac (.and 2)) (by simp [layer11, hbN, hcN])]
      simp only [evalL, layer11, show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide,
        false_and, true_and, hbN, hcN, ↓reduceIte, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_and, Fin.forall_fin_two, Fin.val_zero, Fin.val_one, one_ne_zero,
        decide_true, decide_false, Bool.false_eq_true]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, pMaxTermCountEq, hbN, hbN.le, hcN]
    · rw [evalL_gateLayer_or0 layer11 x q (by simp [layer11, hcond])]
      simp [evalL, hcond]
  rw [evalL_gateLayer_or0 layer11 x q (by simp [layer11, h0, h1, h2])]
  simp [evalL, h0, h1, h2]

/-- Evaluation of layer 12 at selector `a = 0` (`pValidCore`). -/
private theorem evalL_12_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 12 N x 0 b c d = Unbounded.extInterpretation majority
      ((getLayer q 12).2.op N 0 b c d)
        (fun j => maxVal q N x ((getLayer q 12).2.wire N 0 b c d j.val)) := by
  rw [getLayer_12]
  rw [extInterpretation_gateLayer layer12 x q (.ac (.and 5)) (by simp [layer12]), Bool.eq_iff_iff]
  simp only [evalL, pValidCore, ↓reduceIte,
    Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
    Bool.and_eq_true, decide_eq_true_eq]
  have hf5 : ∀ (f : Fin 5 → Bool), (∀ j : Fin 5, f j = true) ↔
      f 0 = true ∧ f 1 = true ∧ f 2 = true ∧ f 3 = true ∧ f 4 = true := fun f =>
    ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4⟩, fun ⟨h0, h1, h2, h3, h4⟩ j => by
      fin_cases j <;> assumption⟩
  have hw0 : layer12.wire N 0 b c d (0 : Fin 5).val = wire4 N 2 2 0 0 0 := rfl
  have hw1 : layer12.wire N 0 b c d (1 : Fin 5).val =
      if 0 < N then wire4 N 2 0 (N - 1) 0 0 else constFalseW N := by simp [layer12]
  have hw2 : layer12.wire N 0 b c d (2 : Fin 5).val = wire4 N 3 2 0 0 0 := rfl
  have hw3 : layer12.wire N 0 b c d (3 : Fin 5).val = wire4 N 10 0 0 0 0 := rfl
  have hw4 : layer12.wire N 0 b c d (4 : Fin 5).val = wire4 N 11 0 0 0 0 := rfl
  rw [hf5, hw0, hw1, hw2, hw3, hw4]
  by_cases h0N : 0 < N
  · simp only [h0N, ↓reduceIte]
    repeat rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, h0N]
    tauto
  · simp only [h0N, ↓reduceIte]
    rw [maxVal_constFalse]
    repeat rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, h0N]

private theorem evalL_12 (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 12 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 12).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 12).2.wire N a b c d j.val)) := by
  by_cases h0 : a = 0
  · subst h0
    exact evalL_12_a0 q x
  rw [getLayer_12]
  by_cases h1 : a = 1
  · subst h1
    by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N
    · rcases hcond with ⟨hb0, hbc, hcN⟩
      rw [extInterpretation_gateLayer layer12 x q (.ac (.and 2))
        (by simp [layer12, hb0, hbc, hcN])]
      simp only [evalL, layer12, show (1 = 0) ↔ False by decide, true_and, hb0, hbc,
        hcN, ↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
        Fin.forall_fin_two, Fin.val_zero, Fin.val_one, decide_true, decide_false,
        Bool.false_eq_true]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      cases hq : q.bound?
      · simp [evalL, hq, hb0, hbc, hcN]
      · simp [evalL, pBadFrameB, hq, hb0, hbc, hcN]
    · rw [evalL_gateLayer_or0 layer12 x q (by simp [layer12, hcond])]
      simp [evalL, hcond]
  by_cases h2 : a = 2
  · subst h2
    by_cases hbN : b < N
    · rw [extInterpretation_gateLayer layer12 x q (.ac (.or N)) (by simp [layer12, hbN]),
        Bool.eq_iff_iff]
      simp only [evalL, layer12, pRescaledMaxHit, show (2 = 0) ↔ False by decide,
        show (2 = 1) ↔ False by decide, false_and, true_and, hbN, decide_true, Bool.true_and,
        ↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
        decide_eq_true_eq]
      refine ⟨fun ⟨p, hp, hm⟩ => ⟨⟨p, hp⟩, ?_⟩, fun ⟨p, hp⟩ => ⟨p.val, p.isLt, ?_⟩⟩
      · dsimp only
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simpa [evalL, hp, hbN] using hm
      · have hpN : p.val < N := p.isLt
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hp
        simpa [evalL, hpN, hbN] using hp
    · rw [evalL_gateLayer_or0 layer12 x q (by simp [layer12, hbN])]
      simp [evalL, hbN]
  rw [evalL_gateLayer_or0 layer12 x q (by simp [layer12, h0, h1, h2])]
  simp [evalL, h0, h1, h2]

/-- Evaluation of layer 13 at selector `a = 3` (`pRescaledBitQ`). -/
private theorem evalL_13_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 13 N x 3 b c d = Unbounded.extInterpretation majority
      ((getLayer q 13).2.op N 3 b c d)
        (fun j => maxVal q N x ((getLayer q 13).2.wire N 3 b c d j.val)) := by
  rw [getLayer_13]
  by_cases hb2 : 2 * b + 1 < N
  · rw [extInterpretation_gateLayer layer13 x q (.ac (.and 3)) (by simp [layer13, hb2])]
    simp only [evalL, pRescaledBitQ, show (3 = 0) ↔ False by decide,
      show (3 = 1) ↔ False by decide, show (3 = 2) ↔ False by decide, false_and, true_and,
      hb2, decide_true, Bool.true_and, ↓reduceIte, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_and, forall_fin_three]
    have hw0 : layer13.wire N 3 b c d (0 : Fin 3).val = wire4 N 1 0 (2 * b) 0 0 := rfl
    have hw1 : layer13.wire N 3 b c d (1 : Fin 3).val = wire4 N 3 3 N (b / 17 + 1) 0 := rfl
    have hw2 : layer13.wire N 3 b c d (2 : Fin 3).val =
        (if b % 17 = 7 then wire4 N 12 2 (b / 17) 0 0
         else if delimit2BitNat (b % 17) = 1 then constTrueW N else constFalseW N) := by
      simp [layer13]
    rw [hw0, hw1, hw2, maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
      maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    by_cases hb17 : b % 17 = 7
    · simp only [hb17, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, show 2 * b < N by omega, show b / 17 + 1 ≤ N by omega,
        show b / 17 < N by omega, Bool.and_assoc]
    · by_cases hdel : delimit2BitNat (b % 17) = 1
      · simp [evalL, show 2 * b < N by omega, show b / 17 + 1 ≤ N by omega,
          hb17, hdel, maxVal_constTrue]
      · simp [evalL, show 2 * b < N by omega, show b / 17 + 1 ≤ N by omega,
          hb17, hdel, maxVal_constFalse]
  · rw [evalL_gateLayer_or0 layer13 x q (by simp [layer13, hb2])]
    simp [evalL, hb2]

private theorem evalL_13_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 13 N x 0 b c d = Unbounded.extInterpretation majority
      ((getLayer q 13).2.op N 0 b c d)
        (fun j => maxVal q N x ((getLayer q 13).2.wire N 0 b c d j.val)) := by
  rw [getLayer_13]
  by_cases hbN : b < N
  · rw [extInterpretation_gateLayer layer13 x q (.ac (.or N)) (by simp [layer13, hbN]),
      Bool.eq_iff_iff]
    cases hq : q.bound?
    · simp only [evalL, layer13, hq, true_and, hbN, ↓reduceIte,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_or, decide_eq_true_eq]
      refine ⟨fun ⟨p, hp, hm⟩ => ⟨⟨p, hp⟩, ?_⟩, fun ⟨p, hp⟩ => ⟨p.val, p.isLt, ?_⟩⟩
      · have hm' := hm
        simp only [pIsFrame, Bool.and_eq_true, decide_eq_true_eq] at hm'
        dsimp only
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simpa [evalL, hq, hm'.1.1.1.1, hm'.1.1.1.2.1, hp] using hm
      · have hpN : p.val < N := p.isLt
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hp
        by_cases hbp : 1 ≤ b ∧ b < p.val
        · simpa [evalL, hq, hbp.1, hbp.2, hpN] using hp
        · simp only [evalL, show (1 = 0) ↔ False by decide, show (1 = 2) ↔ False by decide,
            false_and, true_and, show ¬ (1 ≤ b ∧ b < p.val ∧ p.val < N) by omega, ↓reduceIte] at hp
          exact Bool.noConfusion hp
    · simp only [evalL, layer13, hq, pBadBAtS, true_and, hbN, decide_true, Bool.true_and,
        ↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
        decide_eq_true_eq]
      refine ⟨fun ⟨p, hp, hm⟩ => ⟨⟨p, hp⟩, ?_⟩, fun ⟨p, hp⟩ => ⟨p.val, p.isLt, ?_⟩⟩
      · have hm' := hm
        simp only [pBadFrameB, Bool.and_eq_true, decide_eq_true_eq] at hm'
        dsimp only
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simpa [evalL, hq, hm'.1.1.1, hm'.1.1.2.1, hp] using hm
      · have hpN : p.val < N := p.isLt
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hp
        by_cases hbp : 1 ≤ b ∧ b < p.val
        · simpa [evalL, hq, hbp.1, hbp.2, hpN] using hp
        · simp only [evalL, show (1 = 0) ↔ False by decide, show (1 = 2) ↔ False by decide,
            false_and, true_and, show ¬ (1 ≤ b ∧ b < p.val ∧ p.val < N) by omega, ↓reduceIte] at hp
          exact Bool.noConfusion hp
  · rw [evalL_gateLayer_or0 layer13 x q (by simp [layer13, hbN])]
    simp [evalL, hbN]

private theorem evalL_13 (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) (hb : b < N + 4) :
    evalL q 13 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 13).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 13).2.wire N a b c d j.val)) := by
  by_cases h0 : a = 0
  · subst h0
    exact evalL_13_a0 q x
  by_cases h3 : a = 3
  · subst h3
    exact evalL_13_a3 q x
  rw [getLayer_13]
  by_cases h1 : a = 1
  · subst h1
    by_cases hb2 : 2 * b + 1 < N
    · rw [extInterpretation_gateLayer layer13 x q (.ac (.and 2)) (by simp [layer13, hb2])]
      simp only [evalL, layer13, pShapeQ, show (1 = 0) ↔ False by decide, false_and, true_and,
        hb2, ↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
        Fin.forall_fin_two, Fin.val_zero, Fin.val_one, decide_true, decide_false,
        Bool.false_eq_true]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, show 2 * b < N by omega, show b + 1 ≤ N by omega]
    · rw [evalL_gateLayer_or0 layer13 x q (by simp [layer13, hb2])]
      simp [evalL, hb2]
  by_cases h2 : a = 2
  · subst h2
    by_cases hb2 : 2 * b + 1 < N
    · rw [extInterpretation_gateLayer layer13 x q (.ac (.and 2)) (by simp [layer13, hb2])]
      simp only [evalL, layer13, pRescaledLenQ, show (2 = 0) ↔ False by decide,
        show (2 = 1) ↔ False by decide, false_and, true_and, hb2, ↓reduceIte,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_and, Fin.forall_fin_two,
        Fin.val_zero, Fin.val_one, one_ne_zero, decide_true, decide_false, Bool.false_eq_true]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, show 2 * b < N by omega, show b / 17 + 1 ≤ N by omega]
    · rw [evalL_gateLayer_or0 layer13 x q (by simp [layer13, hb2])]
      simp [evalL, hb2]
  rw [evalL_gateLayer_or0 layer13 x q (by simp [layer13, h0, h1, h2, h3])]
  simp [evalL, h0, h1, h2, h3]

private theorem evalL13_shape_eq (q : MaxTCQuery) {N j : ℕ} (x : BitString N) :
    evalL q 13 N x 1 j 0 0 = pShapeQ x j := by
  by_cases h : 2 * j + 1 < N <;> simp [evalL, h, pShapeQ]

private theorem evalL13_rescaledLen_eq (q : MaxTCQuery) {N j : ℕ} (x : BitString N) :
    evalL q 13 N x 2 j 0 0 = pRescaledLenQ x j := by
  by_cases h : 2 * j + 1 < N <;> simp [evalL, h, pRescaledLenQ]

private theorem evalL13_rescaledBit_eq (q : MaxTCQuery) {N j : ℕ} (x : BitString N) :
    evalL q 13 N x 3 j 0 0 = pRescaledBitQ x j := by
  by_cases h : 2 * j + 1 < N <;> simp [evalL, h, pRescaledBitQ]

private theorem evalL_14 (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 14 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 14).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 14).2.wire N a b c d j.val)) := by
  rw [getLayer_14]
  by_cases hcond : 2 * a + 1 ≤ b ∧ b < c ∧ c < N ∧ d < N ∧
      2 * (b - (2 * a + 1)) + 3 * d ≤ a ∧
      a < 2 * (b - (2 * a + 1)) + 3 * d + 2 * (c - b + 1) + 3
  · rw [extInterpretation_gateLayer layer14 x q (.ac (.and 3))
        (by simp [layer14, hcond, show 2 * a < b by omega]),
      Bool.eq_iff_iff]
    simp only [evalL, pBoundedBitCell, hcond,
      Unbounded.extInterpretation_ac, Unbounded.interpretation_and, decide_eq_true_eq,
      Bool.and_eq_true, forall_fin_three]
    have hw0 : layer14.wire N a b c d (0 : Fin 3).val = wire4 N 4 0 b c 0 := rfl
    have hw1 : layer14.wire N a b c d (1 : Fin 3).val = wire4 N 7 3 b d 0 := rfl
    have hw2 : layer14.wire N a b c d (2 : Fin 3).val =
        (let off := a - (2 * (b - (2 * a + 1)) + 3 * d)
         if off < 2 * (c - b + 1) then (if off % 2 = 1 then b + off / 2 else constTrueW N)
         else if off < 2 * (c - b + 1) + 2 then constTrueW N else constFalseW N) := by
      simp [layer14]
    rw [hw0, hw1, hw2, maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
      maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    let off := a - (2 * (b - (2 * a + 1)) + 3 * d)
    have h1 : b < N := hcond.2.1.trans hcond.2.2.1
    by_cases hoff1 : off < 2 * (c - b + 1)
    · by_cases hoff2 : off % 2 = 1
      · simp only [off, hoff1, hoff2, ↓reduceIte]
        rw [maxVal_lt (by omega : b + off / 2 < N)]
        simp [evalL, off, show 1 ≤ b by omega, h1.le, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1,
          and_assoc]
      · simp [evalL, off, show 1 ≤ b by omega, h1.le, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1,
          hoff1, hoff2, maxVal_constTrue]
    · by_cases hoff3 : off < 2 * (c - b + 1) + 2
      · simp [evalL, off, show 1 ≤ b by omega, h1.le, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1,
          hoff1, hoff3, maxVal_constTrue]
      · simp [evalL, off, hoff1, hoff3, maxVal_constFalse]
  · rw [evalL_gateLayer_or0 layer14 x q (by exact ite_eq_right hcond)]
    simp only [evalL, pBoundedBitCell, decide_eq_false hcond, Bool.false_and]

/-- Evaluation of layer 15 at selector `a = 0` (`pAnyBadB` / existential frame check). -/
private theorem evalL_15_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 15 N x 0 b c d = Unbounded.extInterpretation majority
      ((getLayer q 15).2.op N 0 b c d)
        (fun j => maxVal q N x ((getLayer q 15).2.wire N 0 b c d j.val)) := by
  rw [getLayer_15]
  rw [extInterpretation_gateLayer layer15 x q (.ac (.or N)) (by simp [layer15])]
  cases hq : q.bound?
  · rw [Bool.eq_iff_iff]
    simp only [evalL, layer15, hq, ↓reduceIte, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_or, decide_eq_true_eq]
    refine ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, ?_⟩, fun ⟨j, h⟩ => ⟨j.val, j.isLt, ?_⟩⟩
    · dsimp only
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simpa [evalL, hq, hj] using h
    · have hjN : j.val < N := j.isLt
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at h
      simpa [evalL, hq, hjN] using h
  · rw [Bool.eq_iff_iff]
    simp only [evalL, layer15, hq, pAnyBadB, ↓reduceIte, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_or, decide_eq_true_eq]
    refine ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, ?_⟩, fun ⟨j, h⟩ => ⟨j.val, j.isLt, ?_⟩⟩
    · dsimp only
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simpa [evalL, hq, hj] using h
    · have hjN : j.val < N := j.isLt
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at h
      simpa [evalL, hq, hjN] using h

private theorem evalL_15 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 15 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 15).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 15).2.wire N a b c d j.val)) := by
  by_cases ha4 : a < 4
  · have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases ha_cases with rfl | rfl | rfl | rfl
    · exact evalL_15_a0 q x
    all_goals
      rw [getLayer_15]
      rw [extInterpretation_gateLayer layer15 x q (.ac (.or N)) (by simp [layer15])]
      rw [Bool.eq_iff_iff]
    · simp only [evalL, layer15, show (1 = 0) ↔ False by decide, ↓reduceIte,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_or, decide_eq_true_eq]
      refine ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, ?_⟩, fun ⟨j, h⟩ => ⟨j.val, j.isLt, ?_⟩⟩
      · dsimp only
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega), evalL13_shape_eq]
        exact h
      · have hjN : j.val < N := j.isLt
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega), evalL13_shape_eq] at h
        exact h
    · simp only [evalL, layer15, show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide,
        ↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
        decide_eq_true_eq]
      refine ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, ?_⟩, fun ⟨j, h⟩ => ⟨j.val, j.isLt, ?_⟩⟩
      · dsimp only
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega), evalL13_rescaledLen_eq]
        exact h
      · have hjN : j.val < N := j.isLt
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
          evalL13_rescaledLen_eq] at h
        exact h
    · simp only [evalL, layer15, show (3 = 0) ↔ False by decide, show (3 = 1) ↔ False by decide,
        show (3 = 2) ↔ False by decide, ↓reduceIte, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_or, decide_eq_true_eq]
      refine ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, ?_⟩, fun ⟨j, h⟩ => ⟨j.val, j.isLt, ?_⟩⟩
      · dsimp only
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega), evalL13_rescaledBit_eq]
        exact h
      · have hjN : j.val < N := j.isLt
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
          evalL13_rescaledBit_eq] at h
        exact h
  · rw [getLayer_15, evalL_gateLayer_or0 layer15 x q (by simp [layer15, ha4])]
    simp only [evalL, show a ≠ 0 by omega, show a ≠ 1 by omega, show a ≠ 2 by omega,
      show a ≠ 3 by omega, ↓reduceIte]

private theorem evalL_14_15 (q : MaxTCQuery) {l N a b c d : ℕ} (hl14 : 14 ≤ l) (hl15 : l ≤ 15)
    (x : BitString N) (hb : b < N + 4) (hc : c < N + 4) :
    evalL q l N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q l).2.wire N a b c d j.val)) := by
  have hl_cases : l = 14 ∨ l = 15 := by omega
  rcases hl_cases with rfl | rfl
  · exact evalL_14 q x hb hc
  · exact evalL_15 q x

private theorem evalL_10_15 (q : MaxTCQuery) {l N a b c d : ℕ} (hl10 : 10 ≤ l) (hl15 : l ≤ 15)
    (x : BitString N) (hb : b < N + 4) (hc : c < N + 4) :
    evalL q l N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q l).2.wire N a b c d j.val)) := by
  by_cases h10 : l = 10
  · subst h10
    exact evalL_10 q x hb hc
  · by_cases h11 : l = 11
    · subst h11
      exact evalL_11 q x hb hc
    · by_cases h12 : l = 12
      · subst h12
        exact evalL_12 q x hb hc
      · by_cases h13 : l = 13
        · subst h13
          exact evalL_13 q x hb
        · exact evalL_14_15 q (by omega) hl15 x hb hc

private theorem evalL_16_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 16 N x 2 b c d = Unbounded.extInterpretation majority
      ((getLayer q 16).2.op N 2 b c d)
        (fun j => maxVal q N x ((getLayer q 16).2.wire N 2 b c d j.val)) := by
  rw [getLayer_16]
  by_cases hb2 : 2 * b + 1 < N
  · rw [extInterpretation_gateLayer layer16 x q (.ac (.and 2)) (by simp [layer16, hb2])]
    simp only [evalL, layer16, show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide,
      false_and, true_and, hb2, ↓reduceIte, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_and, Fin.forall_fin_two, Fin.val_zero, Fin.val_one, one_ne_zero,
      decide_true, decide_false, Bool.false_eq_true]
    have hw0 : maxVal q N x (wire4 N 1 0 (2 * b) 0 0) = pFirstFalse x (2 * b) := by
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, show 2 * b < N by omega]
    let S := ∑ j ∈ Finset.range N, (pIsTerm x j).toNat
    have hS : S ≤ N := by
      calc S ≤ ∑ _ ∈ Finset.range N, 1 := Finset.sum_le_sum fun j _ => Bool.toNat_le _
        _ = N := by simp
    have hlhs : pBoundedLenQ x b =
        (pFirstFalse x (2 * b) && decide (b < 2 * (N - (2 * b + 1)) + 3 * S)) := by
      simp only [pBoundedLenQ, hb2, decide_true, Bool.true_and]
      rfl
    rw [hlhs, hw0]
    by_cases hbp : b < 2 * (N - (2 * b + 1))
    · rw [ite_eq_left (decide_eq_true hbp), maxVal_constTrue,
        decide_eq_true (show b < 2 * (N - (2 * b + 1)) + 3 * S by omega)]
      cases pFirstFalse x (2 * b) <;> rfl
    · by_cases hle : (b - 2 * (N - (2 * b + 1))) / 3 + 1 ≤ N
      · have hlt1 : (b - 2 * (N - (2 * b + 1))) / 3 + 1 < N + 1 := Nat.lt_succ_of_le hle
        have h3 : evalL q 3 N x 3 N ((b - 2 * (N - (2 * b + 1))) / 3 + 1) 0 =
            decide ((b - 2 * (N - (2 * b + 1))) / 3 + 1 ≤ S) := by
          simp [evalL, pCountGe, hle, S]
        rw [ite_eq_right (mt of_decide_eq_true hbp), ite_eq_left (decide_eq_true hlt1),
          maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega), h3,
          decide_eq_decide.mpr
            (show b < 2 * (N - (2 * b + 1)) + 3 * S ↔
              (b - 2 * (N - (2 * b + 1))) / 3 + 1 ≤ S by omega)]
        cases pFirstFalse x (2 * b) <;>
          cases decide ((b - 2 * (N - (2 * b + 1))) / 3 + 1 ≤ S) <;> rfl
      · have hnlt : ¬ (b - 2 * (N - (2 * b + 1))) / 3 + 1 < N + 1 := by omega
        rw [ite_eq_right (mt of_decide_eq_true hbp), ite_eq_right (mt of_decide_eq_true hnlt),
          maxVal_constFalse, decide_eq_false (show ¬ b < 2 * (N - (2 * b + 1)) + 3 * S by omega)]
        cases pFirstFalse x (2 * b) <;> rfl
  · rw [evalL_gateLayer_or0 layer16 x q (by simp [layer16, hb2])]
    simp [evalL, hb2]

/-- Evaluation of layer 16 at selector `a = 3` (`pInitCell`). -/
private theorem evalL_16_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 16 N x 3 b c d = Unbounded.extInterpretation majority
      ((getLayer q 16).2.op N 3 b c d)
        (fun j => maxVal q N x ((getLayer q 16).2.wire N 3 b c d j.val)) := by
  rw [getLayer_16]
  by_cases hcond : 2 * b + 1 < N ∧ c < N ∧ 2 ≤ c ∧ d < 2 ∧ b < c * (2 * c.size + 11)
  · rcases hcond with ⟨hb2, hcN, hc2, hd2, hlen⟩
    by_cases hd0 : d = 0
    · rw [extInterpretation_gateLayer layer16 x q (.ac (.and 2))
        (by simp [layer16, hb2, hcN, hc2, hlen, hd0])]
      simp only [evalL, layer16, pInitCell, show (3 = 0) ↔ False by decide,
        show (3 = 1) ↔ False by decide, show (3 = 2) ↔ False by decide, false_and, true_and,
        hb2, hcN, hc2, hlen, hd0, ↓reduceIte, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_and, Fin.forall_fin_two, Fin.val_zero, Fin.val_one, one_ne_zero,
        decide_true, decide_false, Bool.false_eq_true]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, show 2 * b < N by omega, hcN]
    · by_cases hit : initBitAt c b = true
      · rw [extInterpretation_gateLayer layer16 x q (.ac (.and 2))
          (by simp [layer16, hb2, hcN, hc2, show d ≤ 1 by omega, hlen, hit])]
        simp only [evalL, layer16, pInitCell, show (3 = 0) ↔ False by decide,
          show (3 = 1) ↔ False by decide, show (3 = 2) ↔ False by decide, false_and, true_and,
          hb2, hcN, hc2, hd2, hlen, hd0, hit, ↓reduceIte, Unbounded.extInterpretation_ac,
          Unbounded.interpretation_and, Fin.forall_fin_two, Fin.val_zero, Fin.val_one, one_ne_zero,
          decide_true, decide_false, Bool.false_eq_true]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
          maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp [evalL, show 2 * b < N by omega, hcN]
      · rw [evalL_gateLayer_or0 layer16 x q
          (by simp [layer16, hb2, hcN, hc2, show d ≤ 1 by omega, hlen, hd0, hit])]
        simp [evalL, pInitCell, hb2, hcN, hc2, hd2, hlen, hd0, hit]
  · rw [evalL_gateLayer_or0 layer16 x q
        (by dsimp [layer16]; simp only [true_and, ite_eq_right hcond])]
    simp only [evalL, pInitCell, show (3 = 0) ↔ False by decide, show (3 = 1) ↔ False by decide,
      show (3 = 2) ↔ False by decide, false_and, ↓reduceIte, decide_eq_false hcond,
      Bool.false_and]

private theorem evalL_16 (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) (hb : b < N + 4) (hc : c < N + 4) (hd : d < N + 4) :
    evalL q 16 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 16).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 16).2.wire N a b c d j.val)) := by
  by_cases h2 : a = 2
  · subst h2
    exact evalL_16_a2 q x
  by_cases h3 : a = 3
  · subst h3
    exact evalL_16_a3 q x
  rw [getLayer_16]
  by_cases h0 : a = 0
  · subst h0
    rw [extInterpretation_gateLayer layer16 x q (.ac .not) (by simp [layer16])]
    simp only [evalL, layer16, decide_true, ↓reduceIte, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_not]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    cases hq : q.bound? <;> simp [evalL, hq]
  by_cases h1 : a = 1
  · subst h1
    by_cases hcond : b < N ∧ c < N ∧ d < N
    · rcases hcond with ⟨hbN, hcN, hdN⟩
      rw [extInterpretation_gateLayer layer16 x q (.ac (.or N))
          (by simp [layer16, hbN, hcN, hdN]),
        Bool.eq_iff_iff]
      simp only [evalL, layer16, show (1 = 0) ↔ False by decide, true_and,
        hbN, hcN, hdN, ↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
        decide_eq_true_eq]
      refine ⟨fun ⟨t, ht, h⟩ => ⟨⟨t, ht⟩, ?_⟩, fun ⟨t, h⟩ => ⟨t.val, t.isLt, ?_⟩⟩
      · dsimp only
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simpa [evalL] using h
      · have htN : t.val < N := t.isLt
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at h
        simpa [evalL] using h
    · rw [evalL_gateLayer_or0 layer16 x q (by simp [layer16, hcond])]
      simp [evalL, hcond]
  rw [evalL_gateLayer_or0 layer16 x q (by simp [layer16, h0, h1, h2, h3])]
  simp [evalL, h0, h1, h2, h3]

/-- Evaluation of layer 17 at selector `a = 2` (existential `pBoundedLenQ`). -/
private theorem evalL_17_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 17 N x 2 b c d = Unbounded.extInterpretation majority
      ((getLayer q 17).2.op N 2 b c d)
        (fun j => maxVal q N x ((getLayer q 17).2.wire N 2 b c d j.val)) := by
  rw [getLayer_17]
  rw [extInterpretation_gateLayer layer17 x q (.ac (.or N)) (by simp [layer17]), Bool.eq_iff_iff]
  simp only [evalL, layer17, show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide,
    false_and, ↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
    decide_eq_true_eq]
  refine ⟨fun ⟨k, hk, h⟩ => ⟨⟨k, hk⟩, ?_⟩, fun ⟨k, h⟩ => ⟨k.val, k.isLt, ?_⟩⟩
  · have hk2 : 2 * k + 1 < N := by
      simp only [pBoundedLenQ, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1
    simp only [hk2, ↓reduceIte]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simpa [evalL, hk2] using h
  · have hkN : k.val < N := k.isLt
    by_cases hk2 : 2 * k.val + 1 < N
    · simp only [hk2, ↓reduceIte] at h
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at h
      simpa [evalL, hk2] using h
    · simp [hk2, maxVal_constFalse] at h

/-- Evaluation of layer 17 at selector `a = 1` (existential witnesses `b < N` and `c < N`). -/
private theorem evalL_17_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 17 N x 1 b c d = Unbounded.extInterpretation majority
      ((getLayer q 17).2.op N 1 b c d)
        (fun j => maxVal q N x ((getLayer q 17).2.wire N 1 b c d j.val)) := by
  rw [getLayer_17]
  by_cases hcond : b < N ∧ c < N
  · rcases hcond with ⟨hbN, hcN⟩
    rw [extInterpretation_gateLayer layer17 x q (.ac (.or N)) (by simp [layer17, hbN, hcN]),
      Bool.eq_iff_iff]
    simp only [evalL, layer17, show (1 = 0) ↔ False by decide, true_and,
      hbN, hcN, ↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
      decide_eq_true_eq]
    refine ⟨fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, ?_⟩, fun ⟨p, h⟩ => ⟨p.val, p.isLt, ?_⟩⟩
    · dsimp only
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simpa [evalL, hbN, hcN, hp] using h
    · have hpN : p.val < N := p.isLt
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at h
      simpa [evalL, hbN, hcN, hpN] using h
  · rw [evalL_gateLayer_or0 layer17 x q (by simp [layer17, hcond])]
    simp [evalL, hcond]

private theorem evalL_17 (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) (hb : b < N + 4) (_hc : c < N + 4) :
    evalL q 17 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 17).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 17).2.wire N a b c d j.val)) := by
  by_cases h2 : a = 2
  · subst h2
    exact evalL_17_a2 q x
  by_cases h1 : a = 1
  · subst h1
    exact evalL_17_a1 q x
  rw [getLayer_17]
  by_cases h0 : a = 0
  · subst h0
    rw [extInterpretation_gateLayer layer17 x q (.ac (.and 2)) (by simp [layer17])]
    simp only [evalL, layer17, ↓reduceIte, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_and, Fin.forall_fin_two, Fin.val_zero, Fin.val_one, one_ne_zero,
      decide_true, decide_false, Bool.false_eq_true]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
      maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL]
  by_cases h3 : a = 3
  · subst h3
    by_cases hcond : b < N ∧ d < 2
    · rcases hcond with ⟨hbN, hd2⟩
      rw [extInterpretation_gateLayer layer17 x q (.ac (.or N))
          (by simp [layer17, hbN, show d ≤ 1 by omega]),
        Bool.eq_iff_iff]
      simp only [evalL, layer17, show (3 = 0) ↔ False by decide, show (3 = 1) ↔ False by decide,
        show (3 = 2) ↔ False by decide, false_and, true_and, hbN, hd2, ↓reduceIte,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_or, decide_eq_true_eq]
      refine ⟨fun ⟨m, hm, h⟩ => ⟨⟨m, hm⟩, ?_⟩, fun ⟨m, h⟩ => ⟨m.val, m.isLt, ?_⟩⟩
      · dsimp only
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simpa [evalL] using h
      · have hmN : m.val < N := m.isLt
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at h
        simpa [evalL] using h
    · rw [evalL_gateLayer_or0 layer17 x q
          (by dsimp [layer17]; simp only [true_and, ite_eq_right hcond])]
      simp only [evalL, show (3 = 0) ↔ False by decide, show (3 = 1) ↔ False by decide,
        show (3 = 2) ↔ False by decide, false_and, true_and, hcond, ↓reduceIte]
  rw [evalL_gateLayer_or0 layer17 x q (by simp [layer17, h0, h1, h2, h3])]
  simp [evalL, h0, h1, h2, h3]

private theorem evalL_18 (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) (hb : b < N + 4) :
    evalL q 18 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 18).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 18).2.wire N a b c d j.val)) := by
  rw [getLayer_18]
  by_cases h0 : a = 0
  · subst h0
    by_cases hbN : b < N
    · rw [extInterpretation_gateLayer layer18 x q (.ac (.or N)) (by simp [layer18, hbN]),
        Bool.eq_iff_iff]
      simp only [evalL, layer18, true_and, hbN, ↓reduceIte,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_or, decide_eq_true_eq]
      refine ⟨fun ⟨s, hs, h⟩ => ⟨⟨s, hs⟩, ?_⟩, fun ⟨s, h⟩ => ⟨s.val, s.isLt, ?_⟩⟩
      · dsimp only
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simpa [evalL, hbN, hs] using h
      · have hsN : s.val < N := s.isLt
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at h
        simpa [evalL, hbN, hsN] using h
    · rw [evalL_gateLayer_or0 layer18 x q (by simp [layer18, hbN])]
      simp [evalL, hbN]
  by_cases h1 : a = 1
  · subst h1
    by_cases hb2 : b < 2
    · rw [extInterpretation_gateLayer layer18 x q (.ac (.or N))
          (by simp [layer18, show b ≤ 1 by omega]),
        Bool.eq_iff_iff]
      simp only [evalL, layer18, show (1 = 0) ↔ False by decide, false_and, true_and,
        hb2, ↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
        decide_eq_true_eq]
      refine ⟨fun ⟨k, hk, hk2, h⟩ => ⟨⟨k, hk⟩, ?_⟩, fun ⟨k, hk⟩ => ⟨k.val, k.isLt, ?_⟩⟩
      · simp only [hk2, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simpa [evalL, show k < N by omega, hb2] using h
      · have hkN : k.val < N := k.isLt
        by_cases hk2 : 2 * k.val + 1 < N
        · simp only [hk2, ↓reduceIte] at hk
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hk
          simpa [evalL, hkN, hb2, hk2] using hk
        · simp [hk2, maxVal_constFalse] at hk
    · rw [evalL_gateLayer_or0 layer18 x q
          (by dsimp [layer18]; simp only [true_and, ite_eq_right hb2])]
      simp only [evalL, show (1 = 0) ↔ False by decide, false_and, true_and, hb2, ↓reduceIte]
  rw [evalL_gateLayer_or0 layer18 x q (by simp [layer18, h0, h1])]
  simp [evalL, h0, h1]

/-- Evaluation of layer 21 (the output dispatch layer for each `MaxTCQuery`). -/
private theorem evalL_21 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 21 N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q 21).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q 21).2.wire N a b c d j.val)) := by
  rw [getLayer_21]
  by_cases h0 : a = 0
  · subst h0
    rw [extInterpretation_gateLayer (layer21 q) x q (.ac (.and 2)) (by simp [layer21]),
      Bool.eq_iff_iff]
    rcases q with _ | B | _ | B | _ | _ | B | B | _ | B | _ | B
    · simp only [evalL, layer21, MaxTCQuery.bound?, ↓reduceIte, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_and, decide_eq_true_eq, Fin.forall_fin_two, Fin.val_zero,
        Fin.val_one, one_ne_zero]
      rw [maxVal_wire4 .valid x (by omega) (by omega) (by omega) (by omega), maxVal_constTrue]
      simp [evalL]
    · simp only [evalL, layer21, MaxTCQuery.bound?, ↓reduceIte, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_and, decide_eq_true_eq, Fin.forall_fin_two, Fin.val_zero,
        Fin.val_one, one_ne_zero]
      rw [maxVal_wire4 (.validB B) x (by omega) (by omega) (by omega) (by omega),
        maxVal_constTrue]
      simp [evalL, MaxTCQuery.bound?]
    all_goals
      simp only [evalL, layer21, MaxTCQuery.bound?, ↓reduceIte, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_and, decide_eq_true_eq, Fin.forall_fin_two, Fin.val_zero,
        Fin.val_one, one_ne_zero]
      rw [maxVal_wire4 _ x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 _ x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL]
    all_goals simp [MaxTCQuery.bound?]
  · rw [evalL_gateLayer_or0 (layer21 q) x q (by simp [layer21, h0])]
    simp [evalL, h0]

private theorem evalL_19_21 (q : MaxTCQuery) {l N a b c d : ℕ} (hl19 : 19 ≤ l) (hl21 : l ≤ 21)
    (x : BitString N) :
    evalL q l N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q l).2.wire N a b c d j.val)) := by
  have hl_cases : l = 19 ∨ l = 20 ∨ l = 21 := by omega
  rcases hl_cases with rfl | rfl | rfl
  · rw [getLayer_19]
    by_cases h0 : a = 0
    · subst h0
      by_cases hb2 : 2 * b + 1 < N
      · rw [extInterpretation_gateLayer layer19 x q (.ac (.and 2)) (by simp [layer19, hb2])]
        simp only [evalL, layer19, true_and, hb2, ↓reduceIte, Unbounded.extInterpretation_ac,
          Unbounded.interpretation_and, Fin.forall_fin_two, Fin.val_zero, Fin.val_one, one_ne_zero,
          decide_true, decide_false, Bool.false_eq_true]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
          maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp [evalL, show 2 * b < N by omega, show b < N by omega]
      · rw [evalL_gateLayer_or0 layer19 x q (by simp [layer19, hb2])]
        simp [evalL, hb2]
    · rw [evalL_gateLayer_or0 layer19 x q (by simp [layer19, h0])]
      simp [evalL, h0]
  · rw [getLayer_20]
    by_cases h0 : a = 0
    · subst h0
      rw [extInterpretation_gateLayer layer20 x q (.ac (.or N)) (by simp [layer20]),
        Bool.eq_iff_iff]
      simp only [evalL, layer20, ↓reduceIte, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_or, decide_eq_true_eq]
      refine ⟨fun ⟨k, hk, hk2, h1, h2⟩ => ⟨⟨k, hk⟩, ?_⟩, fun ⟨k, hk⟩ => ⟨k.val, k.isLt, ?_⟩⟩
      · simp only [hk2, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simpa [evalL, hk2, Bool.and_eq_true, decide_eq_true_eq] using ⟨h1, h2⟩
      · have hkN : k.val < N := k.isLt
        by_cases hk2 : 2 * k.val + 1 < N
        · simp only [hk2, ↓reduceIte] at hk
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] at hk
          simp only [evalL, hk2, true_and, ↓reduceIte, Bool.and_eq_true,
            decide_eq_true_eq] at hk
          exact ⟨hk2, hk.1, hk.2⟩
        · simp [hk2, maxVal_constFalse] at hk
    · rw [evalL_gateLayer_or0 layer20 x q (by simp [layer20, h0])]
      simp [evalL, h0]
  · exact evalL_21 q x

private theorem evalL_16_21 (q : MaxTCQuery) {l N a b c d : ℕ} (hl16 : 16 ≤ l) (hl21 : l ≤ 21)
    (x : BitString N) (hb : b < N + 4) (hc : c < N + 4) (hd : d < N + 4) :
    evalL q l N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q l).2.wire N a b c d j.val)) := by
  by_cases h16 : l = 16
  · subst h16; exact evalL_16 q x hb hc hd
  · by_cases h17 : l = 17
    · subst h17; exact evalL_17 q x hb hc
    · by_cases h18 : l = 18
      · subst h18; exact evalL_18 q x hb
      · exact evalL_19_21 q (by omega) hl21 x

private theorem maxTC_hval_gate (q : MaxTCQuery) (N : ℕ) (x : BitString N)
    (g : Fin ((maxTC q).numG N)) :
    maxVal q N x (N + g.val) =
      Unbounded.extInterpretation majority ((maxTC q).op N g.val)
        (fun j => maxVal q N x ((maxTC q).wireAt N g.val j.val)) := by
  have hs_pos : 0 < stride4 N := stride4_pos N
  have hl : layerIdx g.val N < 22 :=
    (Nat.div_lt_iff_lt_mul hs_pos).mpr (by simpa [maxTC, Nat.mul_comm] using g.isLt)
  obtain ⟨ha, hb, hc, hd⟩ := coord_lt g.val N
  have hval_lhs : maxVal q N x (N + g.val) =
      evalL q (layerIdx g.val N) N x (coordA g.val N) (coordB g.val N) (coordC g.val N)
        (coordD g.val N) := by
    simp [maxVal]
  rw [hval_lhs]
  dsimp [maxTC, maxTCOp, maxTCWireAt]
  by_cases h1 : layerIdx g.val N ≤ 4
  · exact evalL_0_4 q h1 x ha hb hc
  · by_cases h2 : layerIdx g.val N ≤ 9
    · exact evalL_5_9 q (by omega) h2 x ha hb hc
    · by_cases h3 : layerIdx g.val N ≤ 15
      · exact evalL_10_15 q (by omega) h3 x hb hc
      · exact evalL_16_21 q (by omega) (by omega) x hb hc hd

/-! ### Part 5c: Circuit semantics vs. `MaxInstance` and `BoundedMaxInstance` -/

private theorem pIsTerm_iff_isTerm1 {N k : ℕ} (x : BitString N) (h2k : 2 * k + 1 < N)
    (hff : pFirstFalse x (2 * k) = true) :
    let u := (List.ofFn x).drop (2 * k + 1)
    (∀ p ≤ 2 * k, pIsTerm x p = false) ∧
      (∀ p, 2 * k < p → p < N → (pIsTerm x p = true ↔ IsTerm1 u (p - 2 * k))) := by
  simp only [pFirstFalse, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hff
  rcases hff with ⟨⟨_, hx2k⟩, hones⟩
  let u := (List.ofFn x).drop (2 * k + 1)
  have hu_len : u.length = N - (2 * k + 1) := by simp [u]
  have hx_uBit : ∀ j, 2 * k ≤ j → j < N → xBit x j = uBit u (j - 2 * k) := fun j hj hjN => by
    by_cases hjk : j = 2 * k
    · subst hjk; simp [uBit, hx2k]
    · simp only [uBit, show j - 2 * k ≠ 0 by omega, ↓reduceIte, List.getD_eq_getElem?_getD,
        u, List.getElem?_drop, show 2 * k + 1 + (j - 2 * k - 1) = j by omega,
        xBit, hjN, ↓reduceDIte, List.getElem?_ofFn, Option.getD_some]
  refine ⟨fun p hp => ?_, fun p hp2k hpN => ?_⟩
  · simp only [pIsTerm, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_exists, not_and]
    by_cases hpN : p < N
    · right; intro q hq hsp
      simp only [pTermSpan, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsp
      exact Bool.noConfusion ((hones q (by omega)).symm.trans hsp.1.1.2)
    · left; exact hpN
  · simp only [pIsTerm, hpN, decide_true, Bool.true_and, decide_eq_true_eq, pTermSpan,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · rintro ⟨q, hqp, ⟨⟨⟨hqp', _, hpar⟩, hxq⟩, hxp⟩, hbtw⟩
      have hq2k : 2 * k ≤ q := by
        by_contra hlt
        exact Bool.noConfusion ((hones q (by omega)).symm.trans hxq)
      refine ⟨by omega, by rw [hu_len]; omega, by rwa [← hx_uBit p hp2k.le hpN], q - 2 * k,
        by omega, by rwa [← hx_uBit q hq2k (hqp.trans hpN)], fun r hr1 hr2 => ?_, by omega⟩
      have := hbtw (2 * k + r) (by omega) (by omega)
      rwa [hx_uBit (2 * k + r) (by omega) (by omega), Nat.add_sub_cancel_left] at this
    · rintro ⟨_, _, hup, q', hq'p, huq', hbtw, hpar⟩
      refine ⟨2 * k + q', by omega, ⟨⟨⟨by omega, trivial, by omega⟩, ?_⟩, ?_⟩,
        fun r hr1 hr2 => ?_⟩
      · rwa [hx_uBit (2 * k + q') (by omega) (by omega), Nat.add_sub_cancel_left]
      · rwa [hx_uBit p hp2k.le hpN]
      · have := hbtw (r - 2 * k) (by omega) (by omega)
        rwa [← hx_uBit r (by omega) (hr1.trans hpN)] at this

private theorem pIsFrame_iff_frame1 {N k : ℕ} (x : BitString N) (h2k : 2 * k + 1 < N)
    (hff : pFirstFalse x (2 * k) = true) :
    let u := (List.ofFn x).drop (2 * k + 1)
    ∀ s p, pIsFrame x s p = true ↔
      2 * k + 1 ≤ s ∧ s < p ∧ p < N ∧
        (s - 2 * k = 1 ∨ IsTerm1 u (s - 2 * k - 1)) ∧ IsTerm1 u (p - 2 * k) ∧
        ∀ r', s - 2 * k ≤ r' → r' < p - 2 * k → ¬ IsTerm1 u r' := by
  obtain ⟨hlow, hshift⟩ := pIsTerm_iff_isTerm1 x h2k hff
  let u := (List.ofFn x).drop (2 * k + 1)
  have hff_eq : ∀ m, pFirstFalse x m = true ↔ m = 2 * k := fun m => by
    have hff' := hff
    simp only [pFirstFalse, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hff' ⊢
    refine ⟨fun hm => by_contra fun hne => ?_, fun h => h ▸ hff'⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Bool.noConfusion ((hff'.2 m hlt).symm.trans hm.1.2)
    · exact Bool.noConfusion ((hm.2 (2 * k) hgt).symm.trans hff'.1.2)
  dsimp only
  intro s p
  simp only [pIsFrame, pIsStart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨hs0, hsp, hpN⟩, hs1, hstart⟩, htp⟩, hnone⟩
    have hs2k : 2 * k + 1 ≤ s := by
      rcases hstart with hsff | hst
      · rw [hff_eq (s - 1)] at hsff; omega
      · by_contra hlt; exact Bool.noConfusion ((hlow (s - 1) (by omega)).symm.trans hst)
    have hst1 : s - 2 * k = 1 ∨ IsTerm1 u (s - 2 * k - 1) := by
      rcases hstart with hsff | hst
      · rw [hff_eq (s - 1)] at hsff; left; omega
      · right
        have hlt : 2 * k < s - 1 := by
          by_contra hle; exact Bool.noConfusion ((hlow (s - 1) (by omega)).symm.trans hst)
        simpa [u, show s - 2 * k - 1 = s - 1 - 2 * k by omega] using
          (hshift (s - 1) hlt (by omega)).mp hst
    refine ⟨hs2k, hsp, hpN, hst1, (hshift p (by omega) hpN).mp htp, fun r' hr1 hr2 htr => ?_⟩
    exact Bool.noConfusion (((hshift (2 * k + r') (by omega) (by omega)).mpr
      (by simpa using htr)).symm.trans (hnone (2 * k + r') (by omega) (by omega)))
  · rintro ⟨hs2k, hsp, hpN, hstart, htp, hnone⟩
    have hs_start : pFirstFalse x (s - 1) = true ∨ pIsTerm x (s - 1) = true := by
      rcases hstart with h1 | ht
      · left; exact (hff_eq (s - 1)).mpr (by omega)
      · right
        have := ht.1
        exact (hshift (s - 1) (by omega) (by omega)).mpr
          (by simpa [show s - 1 - 2 * k = s - 2 * k - 1 by omega] using ht)
    refine ⟨⟨⟨⟨by omega, hsp, hpN⟩, ⟨by omega, hsp.trans hpN⟩, hs_start⟩,
      (hshift p (by omega) hpN).mpr htp⟩, fun r hsr hrp => ?_⟩
    exact Bool.eq_false_iff.mpr fun htr =>
      hnone (r - 2 * k) (by omega) (by omega) ((hshift r (by omega) (hrp.trans hpN)).mp htr)

private theorem isTerm1_encIntList_iff (entries : List ℤ) (hent : entries ≠ [])
    (hpos : ∀ z ∈ entries, 0 < z) :
    ∀ p, IsTerm1 (encIntList entries) p ↔
      ∃ t : Fin entries.length,
        p = ∑ j ∈ Finset.range (t.val + 1), (delimit (encIntBin (entries.getD j 0))).length := by
  induction entries with
  | nil => exact absurd rfl hent
  | cons z rest ih =>
    have hz_pos : 0 < z := hpos z List.mem_cons_self
    have hw_ne : encIntBin z ≠ [] := by simp [encIntBin]
    have hdw := isTerm1_delimit_append hw_ne (rest := encIntList rest)
    intro p
    rw [encIntList, encList_cons, hdw]
    cases rest with
    | nil =>
      have hno : ∀ q, ¬ IsTerm1 [] q := fun q h => by have := h.1; have := h.2.1; simp at *; omega
      simp [hno]
    | cons z2 rest2 =>
      have ih' := ih (List.cons_ne_nil _ _) (fun v hv => hpos v (List.mem_cons_of_mem _ hv))
      constructor
      · rintro (rfl | ⟨hlt, hr⟩)
        · exact ⟨0, by simp⟩
        · obtain ⟨t, ht⟩ := (ih' _).mp hr
          refine ⟨t.succ, ?_⟩
          rw [Fin.val_succ, Finset.sum_range_succ']
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          omega
      · rintro ⟨t, rfl⟩
        cases t using Fin.cases with
        | zero =>
          left
          simp
        | succ t =>
          right
          have hlen_pos : 0 < (delimit (encIntBin z)).length := by
            rw [length_delimit]; omega
          have hz2_pos : 0 < (delimit (encIntBin z2)).length := by
            rw [length_delimit]; omega
          have hfirst : (delimit (encIntBin z2)).length ≤
              ∑ j ∈ Finset.range (t.val + 1),
                (delimit (encIntBin ((z2 :: rest2).getD j 0))).length := by
            calc (delimit (encIntBin z2)).length
                = (delimit (encIntBin ((z2 :: rest2).getD 0 0))).length := by simp
              _ ≤ ∑ j ∈ Finset.range (t.val + 1),
                    (delimit (encIntBin ((z2 :: rest2).getD j 0))).length :=
                  Finset.single_le_sum (f := fun j =>
                      (delimit (encIntBin ((z2 :: rest2).getD j 0))).length)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos _))
          rw [Fin.val_succ, Finset.sum_range_succ']
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          refine ⟨by omega, (ih' _).mpr ⟨t, by rw [Nat.add_sub_cancel]⟩⟩

private def frameLen (z : ℤ) : ℕ := (delimit (encIntBin z)).length

private def start1 (entries : List ℤ) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range t, frameLen (entries.getD j 0) + 1

private def end1 (entries : List ℤ) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (t + 1), frameLen (entries.getD j 0)

private theorem frameLen_pos_val (z : ℤ) (hz : 0 < z) :
    frameLen z = 2 * (z.natAbs.size + 1) + 1 ∧ 5 ≤ frameLen z := by
  have h1 : 1 ≤ z.natAbs.size := Nat.size_pos.mpr (by omega)
  have hval : frameLen z = 2 * (z.natAbs.size + 1) + 1 := by
    rw [frameLen, length_delimit, length_encIntBin]
  exact ⟨hval, by rw [hval]; omega⟩

private theorem sum_frameLen_eq_length (entries : List ℤ) :
    ∑ j ∈ Finset.range entries.length, frameLen (entries.getD j 0) =
      (encIntList entries).length := by
  induction entries with
  | nil => rfl
  | cons z rest ih =>
    rw [List.length_cons, Finset.sum_range_succ', encIntList, encList_cons, List.length_append]
    have hfz : (delimit (encIntBin z)).length = frameLen z := rfl
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hfz]
    simp only [encIntList] at ih
    omega

private theorem length_le_encIntList (entries : List ℤ) (hpos : ∀ z ∈ entries, 0 < z) :
    entries.length ≤ (encIntList entries).length := by
  rw [← sum_frameLen_eq_length]
  calc entries.length = ∑ _ ∈ Finset.range entries.length, 1 := by simp
    _ ≤ ∑ j ∈ Finset.range entries.length, frameLen (entries.getD j 0) :=
      Finset.sum_le_sum fun j hj => by
        have := (frameLen_pos_val _ (hpos _ (List.getElem_mem (Finset.mem_range.mp hj)))).2
        simp [List.getD_eq_getElem?_getD, Finset.mem_range.mp hj]
        omega

private theorem end1_strictMono (entries : List ℤ) (hpos : ∀ z ∈ entries, 0 < z)
    {t₁ t₂ : ℕ} (ht : t₁ < t₂) (ht₂ : t₂ < entries.length) :
    end1 entries t₁ < end1 entries t₂ := by
  have : t₁ + 1 ≤ t₂ := ht
  have hd : 0 < frameLen (entries.getD t₂ 0) := by
    have hmem : entries[t₂]'ht₂ ∈ entries := List.getElem_mem ht₂
    have := (frameLen_pos_val _ (hpos _ hmem)).2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht₂, Option.getD_some]
    omega
  have hle : ∑ j ∈ Finset.range (t₁ + 1), frameLen (entries.getD j 0) ≤
      ∑ j ∈ Finset.range t₂, frameLen (entries.getD j 0) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono this)
  simp only [end1]
  rw [Finset.sum_range_succ (fun j => frameLen (entries.getD j 0)) t₂]
  omega

private theorem isFrame1_encIntList_mp (entries : List ℤ) (hent : entries ≠ [])
    (hpos : ∀ z ∈ entries, 0 < z)
    (hit' : ∀ q, IsTerm1 (encIntList entries) q ↔ ∃ t : Fin entries.length, q = end1 entries t.val)
    {s' p' : ℕ} (hs'lt : s' < p')
    (hs' : s' = 1 ∨ IsTerm1 (encIntList entries) (s' - 1))
    (hp' : IsTerm1 (encIntList entries) p')
    (hnone : ∀ r', s' ≤ r' → r' < p' → ¬ IsTerm1 (encIntList entries) r') :
    ∃ t : Fin entries.length, s' = start1 entries t.val ∧ p' = end1 entries t.val := by
  have heq : ∀ j (hj : j < entries.length), entries.getD j 0 = entries[j] := fun j hj => by
    simp [List.getD_eq_getElem?_getD, hj]
  obtain ⟨t, rfl⟩ := (hit' p').mp hp'
  rcases hs' with rfl | hs'
  · have ht0 : t.val = 0 := by
      by_contra hne
      have h0len : 0 < entries.length := List.length_pos_of_ne_nil hent
      have hlt := end1_strictMono entries hpos (Nat.pos_of_ne_zero hne) t.isLt
      have h1 : 1 ≤ end1 entries 0 := by
        have := (frameLen_pos_val _ (hpos _ (List.getElem_mem h0len))).2
        simp only [end1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, heq 0 h0len]
        omega
      exact hnone (end1 entries 0) h1 hlt ((hit' _).mpr ⟨⟨0, h0len⟩, rfl⟩)
    exact ⟨t, by simp [start1, ht0], rfl⟩
  · obtain ⟨u, hu⟩ := (hit' (s' - 1)).mp hs'
    have hs1 : 1 ≤ s' := by have := hs'.1; omega
    have hsu : s' = start1 entries (u.val + 1) := by simp [start1, end1] at hu ⊢; omega
    have hut : u.val < t.val := by
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq' | hlt'
      · have : end1 entries t.val = end1 entries u.val := by rw [heq']
        omega
      · have := end1_strictMono entries hpos hlt' u.isLt; omega
    have hu1 : u.val + 1 = t.val := by
      by_contra hne
      have hlt := end1_strictMono entries hpos (show u.val + 1 < t.val by omega) t.isLt
      have hge : start1 entries (u.val + 1) ≤ end1 entries (u.val + 1) := by
        have hm : entries[u.val + 1]'(by omega) ∈ entries := List.getElem_mem (by omega)
        have := (frameLen_pos_val _ (hpos _ hm)).2
        rw [start1, end1, Finset.sum_range_succ _ (u.val + 1), heq (u.val + 1) (by omega)]
        omega
      exact hnone _ (hsu ▸ hge) hlt ((hit' _).mpr ⟨⟨u.val + 1, by omega⟩, rfl⟩)
    exact ⟨t, by rw [hsu, hu1], rfl⟩

private theorem isFrame1_encIntList_iff (entries : List ℤ) (hent : entries ≠ [])
    (hpos : ∀ z ∈ entries, 0 < z) :
    ∀ s' p', s' < p' ∧ (s' = 1 ∨ IsTerm1 (encIntList entries) (s' - 1)) ∧
        IsTerm1 (encIntList entries) p' ∧
        (∀ r', s' ≤ r' → r' < p' → ¬ IsTerm1 (encIntList entries) r') ↔
      ∃ t : Fin entries.length, s' = start1 entries t.val ∧ p' = end1 entries t.val := by
  have heq : ∀ j (hj : j < entries.length), entries.getD j 0 = entries[j] := fun j hj => by
    simp [List.getD_eq_getElem?_getD, hj]
  have hit' : ∀ q, IsTerm1 (encIntList entries) q ↔
      ∃ t : Fin entries.length, q = end1 entries t.val :=
    fun q => isTerm1_encIntList_iff entries hent hpos q
  intro s' p'
  refine ⟨fun ⟨hs'lt, hs', hp', hnone⟩ =>
      isFrame1_encIntList_mp entries hent hpos hit' hs'lt hs' hp' hnone, ?_⟩
  rintro ⟨t, rfl, rfl⟩
  have hsp : start1 entries t.val < end1 entries t.val := by
    have := (frameLen_pos_val _ (hpos _ (List.getElem_mem t.isLt))).2
    rw [start1, end1, Finset.sum_range_succ, heq t.val t.isLt]; omega
  refine ⟨hsp, ?_, (hit' _).mpr ⟨t, rfl⟩, fun r' hr1 hr2 htr => ?_⟩
  · cases hk : t.val with
    | zero => left; simp [start1]
    | succ u =>
      right; simp only [start1, Nat.add_sub_cancel]; exact (hit' _).mpr ⟨⟨u, by omega⟩, rfl⟩
  · obtain ⟨rIdx, rfl⟩ := (hit' r').mp htr
    have hrt : rIdx.val < t.val := by
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq' | hlt'
      · rw [heq'] at hr2; exact lt_irrefl _ hr2
      · have := end1_strictMono entries hpos hlt' rIdx.isLt; omega
    have hle : end1 entries rIdx.val ≤ end1 entries (t.val - 1) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have : start1 entries t.val = end1 entries (t.val - 1) + 1 := by
      cases hk : t.val with | zero => omega | succ u => simp [start1, end1]
    omega

private theorem encIntList_getElem?_slice (entries : List ℤ) (t : Fin entries.length)
    (r : ℕ) (hr : r < frameLen entries[t.val]) :
    (encIntList entries)[(start1 entries t.val - 1) + r]? =
      some ((delimit (encIntBin entries[t.val]))[r]'hr) := by
  induction entries with
  | nil => exact t.elim0
  | cons z rest ih =>
    cases t using Fin.cases with
    | zero =>
      simp only [start1, Fin.val_zero, Finset.range_zero, Finset.sum_empty, Nat.sub_self, zero_add,
        List.getElem_cons_zero, encIntList, encList_cons]
      have hr' : r < (delimit (encIntBin z)).length := by simpa [frameLen] using hr
      rw [List.getElem?_append_left hr', List.getElem?_eq_getElem hr']
    | succ t =>
      have hstart : start1 (z :: rest) t.succ.val - 1 =
          frameLen z + (start1 rest t.val - 1) := by
        simp only [start1, Fin.val_succ, Finset.sum_range_succ', List.getD_cons_zero,
          List.getD_cons_succ]
        omega
      rw [hstart, Nat.add_assoc, encIntList, encList_cons,
        List.getElem?_append_right (by simp [frameLen])]
      simpa [frameLen] using ih t hr

private theorem nat_testBit_size_sub_one {n : ℕ} (hn : 0 < n) :
    n.testBit (n.size - 1) = true := by
  have hs : 0 < n.size := Nat.size_pos.mpr hn
  have hlo : 2 ^ (n.size - 1) ≤ n := by
    by_contra hlt
    have := Nat.size_le.mpr (show n < 2 ^ (n.size - 1) by omega)
    omega
  have hhi : n < 2 ^ n.size := Nat.size_le.mp le_rfl
  have hpow : 2 ^ n.size = 2 ^ (n.size - 1) * 2 := by
    conv_lhs => rw [show n.size = (n.size - 1) + 1 by omega, Nat.pow_succ]
  have hdiv : n / 2 ^ (n.size - 1) = 1 := by
    have hp : 0 < 2 ^ (n.size - 1) := by positivity
    have h1 : 1 ≤ n / 2 ^ (n.size - 1) := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have h2 : n / 2 ^ (n.size - 1) < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    omega
  have hsh : (n >>> (n.size - 1)).testBit 0 = n.testBit (n.size - 1) := by
    rw [Nat.testBit_shiftRight, Nat.add_zero]
  rw [← hsh, Nat.shiftRight_eq_div_pow, hdiv]
  rfl

private theorem length_ofFn_encProd_encUnary {α : Type} (enc : α ↪ List Bool)
    {N k : ℕ} (x : BitString N) (a : α) (hx : List.ofFn x = encProd encUnary enc (k, a)) :
    N = 2 * k + 1 + (enc a).length := by
  have h := congrArg List.length hx
  simpa [encProd_apply, length_delimit, encUnary_apply] using h

private theorem xBit_encProd_slice {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries))
    (t : Fin entries.length) (r : ℕ) (hr : r < frameLen entries[t.val]) :
    xBit x (2 * k + start1 entries t.val + r) = (delimit (encIntBin entries[t.val]))[r]'hr := by
  obtain ⟨_, _, _, hdrop⟩ :=
    (ofFn_eq_encProd_encUnary_encBits_iff x k (encIntList entries)).mp hx
  have hN := length_ofFn_encProd_encUnary encIntList x entries hx
  have hle : end1 entries t.val ≤ (encIntList entries).length := by
    rw [← sum_frameLen_eq_length entries]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt t.isLt))
  have he : end1 entries t.val = start1 entries t.val - 1 + frameLen entries[t.val] := by
    simp [end1, start1, Finset.sum_range_succ, List.getD_eq_getElem?_getD, t.isLt]
  have hlt : 2 * k + start1 entries t.val + r < N := by omega
  have hd := congrArg (fun l : List Bool => l[(start1 entries t.val - 1) + r]?) hdrop
  rw [List.getElem?_drop, List.getElem?_ofFn, dite_eq_left (by omega),
    encIntList_getElem?_slice entries t r hr, Option.some.injEq] at hd
  rw [show 2 * k + start1 entries t.val + r = 2 * k + 1 + (start1 entries t.val - 1 + r) by
    simp only [start1]; omega]
  dsimp only [xBit]
  rw [dite_eq_left (by omega)]
  exact hd.symm

private theorem xBit_of_encProd_encIntList {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries))
    (t : Fin entries.length) (htpos : 0 < entries[t.val]) :
    let s := 2 * k + start1 entries t.val
    let p := 2 * k + end1 entries t.val
    p - s = 2 * (entries[t.val].natAbs.size + 1) ∧
    xBit x (s + 1) = false ∧ xBit x (p - 1) = true ∧
    ∀ i (_hi : i < entries[t.val].natAbs.size),
      xBit x (s + 3 + 2 * i) = entries[t.val].natAbs.testBit i := by
  have he : end1 entries t.val = start1 entries t.val - 1 + frameLen entries[t.val] := by
    simp [end1, start1, Finset.sum_range_succ, List.getD_eq_getElem?_getD, t.isLt]
  have hfl := (frameLen_pos_val _ htpos).1
  have hs1 : 1 ≤ start1 entries t.val := by simp [start1]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have h1 := xBit_encProd_slice x entries hx t 1 (by omega)
    simp only [delimit_eq_ofFn_bits] at h1
    simpa [encIntBin_apply, show ¬ (entries[t.val] < 0) by omega,
      show 1 ≠ 2 * (entries[t.val].natAbs.bits.length + 1) by omega] using h1
  · have hidx : 2 * k + end1 entries t.val - 1 =
        2 * k + start1 entries t.val + (2 * entries[t.val].natAbs.size + 1) := by omega
    have hlast := xBit_encProd_slice x entries hx t (2 * entries[t.val].natAbs.size + 1) (by omega)
    rw [← hidx] at hlast
    simp only [delimit_eq_ofFn_bits, List.getElem_ofFn] at hlast
    have hnat : 0 < entries[t.val].natAbs := by omega
    have hs_pos : 0 < entries[t.val].natAbs.size := Nat.size_pos.mpr hnat
    have hlenb := length_encIntBin entries[t.val]
    simp only [hlenb,
      show 2 * entries[t.val].natAbs.size + 1 ≠ 2 * (entries[t.val].natAbs.size + 1) by omega,
      ↓reduceIte, show (2 * entries[t.val].natAbs.size + 1) % 2 ≠ 0 by omega,
      show (2 * entries[t.val].natAbs.size + 1) / 2 = entries[t.val].natAbs.size by omega] at hlast
    rw [hlast, encIntBin_apply]
    have hcons : (decide (entries[t.val] < 0) :: entries[t.val].natAbs.bits).getD
        entries[t.val].natAbs.size false =
        entries[t.val].natAbs.bits.getD (entries[t.val].natAbs.size - 1) false := by
      cases hs' : entries[t.val].natAbs.size with | zero => omega | succ m => simp
    rw [hcons, bits_getD_eq_testBit, nat_testBit_size_sub_one hnat]
  · intro i hi
    have hb := xBit_encProd_slice x entries hx t (3 + 2 * i) (by omega)
    simp only [delimit_eq_ofFn_bits, List.getElem_ofFn, Fin.val_cast, length_encIntBin,
      show 3 + 2 * i ≠ 2 * (entries[t.val].natAbs.size + 1) by omega, ↓reduceIte,
      show (3 + 2 * i) % 2 ≠ 0 by omega,
      show (3 + 2 * i) / 2 = i + 1 by omega] at hb
    have hcons : (encIntBin entries[t.val]).getD (i + 1) false =
        entries[t.val].natAbs.testBit i := by
      simp only [encIntBin_apply, List.getD_cons_succ]
      exact bits_getD_eq_testBit _ _
    rw [hcons] at hb
    simpa [Nat.add_assoc] using hb

private theorem pFirstFalse_of_encProd {N k : ℕ} (x : BitString N) (w : List Bool)
    (hw : 0 < w.length) (hx : List.ofFn x = encProd encUnary encBits (k, w)) :
    2 * k + 1 < N ∧ pFirstFalse x (2 * k) = true ∧ pValidPrefix x = true ∧
      ∀ m, pFirstFalse x m = true ↔ m = 2 * k := by
  obtain ⟨h2k, hones, hzero, hdrop⟩ :=
    (ofFn_eq_encProd_encUnary_encBits_iff x k w).mp hx
  have hlen : 2 * k + 1 < N := by have := congrArg List.length hdrop; simp at this; omega
  have hff : pFirstFalse x (2 * k) = true := by
    simp only [pFirstFalse, h2k, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    refine ⟨by simp [xBit, h2k, hzero], fun r hr => ?_⟩
    simp [xBit, hr.trans h2k, hones ⟨r, hr.trans h2k⟩ hr]
  have hvp : pValidPrefix x = true := by
    simp only [pValidPrefix, decide_eq_true_eq]
    exact ⟨k, by omega, hlen, hff⟩
  refine ⟨hlen, hff, hvp, fun m => ⟨fun hm => ?_, fun h => h ▸ hff⟩⟩
  simp only [pFirstFalse, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Bool.noConfusion
      ((hones ⟨m, hm.1.1⟩ hlt).symm.trans (by simpa [xBit, hm.1.1] using hm.1.2))
  · exact Bool.noConfusion ((hm.2 (2 * k) hgt).symm.trans
      (show xBit x (2 * k) = false by simp [xBit, h2k, hzero]))

private theorem pIsTerm_of_encProd_iff {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) :
    ∀ j < N, pIsTerm x j = true ↔ ∃ t : Fin entries.length, j = 2 * k + end1 entries t.val := by
  have hlen_pos : 0 < (encIntList entries).length := by
    rw [← sum_frameLen_eq_length]
    have h0 := List.length_pos_of_ne_nil hent
    have hfl := (frameLen_pos_val _ (hpos _ (List.getElem_mem h0))).2
    have hle : frameLen (entries.getD 0 0) ≤
        ∑ j ∈ Finset.range entries.length, frameLen (entries.getD j 0) :=
      Finset.single_le_sum (f := fun j => frameLen (entries.getD j 0))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h0)
    have h00 : entries.getD 0 0 = entries[0] := by simp [List.getD_eq_getElem?_getD, h0]
    rw [h00] at hle
    omega
  obtain ⟨h2k, hff, _, _⟩ := pFirstFalse_of_encProd x (encIntList entries) hlen_pos hx
  obtain ⟨_, _, _, hdrop⟩ :=
    (ofFn_eq_encProd_encUnary_encBits_iff x k (encIntList entries)).mp hx
  obtain ⟨hlow, hshift⟩ := pIsTerm_iff_isTerm1 x h2k hff
  have heq : ∀ i (hi : i < entries.length), entries.getD i 0 = entries[i] := fun i hi => by
    simp [List.getD_eq_getElem?_getD, hi]
  intro j hjN
  by_cases hj : 2 * k < j
  · rw [hshift j hj hjN, ← hdrop, isTerm1_encIntList_iff entries hent hpos]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, by simp only [end1, frameLen] at ht ⊢; omega⟩,
      fun ⟨t, hjt⟩ => ⟨t, by simp only [end1, frameLen, hjt, Nat.add_sub_cancel_left]⟩⟩
  · refine ⟨fun h => absurd h (by simp [hlow j (by omega)]), ?_⟩
    rintro ⟨t, rfl⟩
    have h0 : 0 < frameLen (entries.getD t.val 0) := by
      have := (frameLen_pos_val _ (hpos _ (List.getElem_mem t.isLt))).2
      rw [heq t.val t.isLt]
      omega
    have hpos_e : 0 < end1 entries t.val := by
      rw [end1, Finset.sum_range_succ]; omega
    omega

private theorem start1_strictMono (entries : List ℤ) (hpos : ∀ z ∈ entries, 0 < z)
    {t₁ t₂ : ℕ} (ht : t₁ < t₂) (ht₂ : t₂ < entries.length) :
    start1 entries t₁ < start1 entries t₂ := by
  have h0 : 0 < frameLen (entries.getD t₁ 0) := by
    have hm : entries[t₁]'(ht.trans ht₂) ∈ entries := List.getElem_mem (ht.trans ht₂)
    have := (frameLen_pos_val _ (hpos _ hm)).2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (ht.trans ht₂),
      Option.getD_some]
    omega
  have hle : ∑ j ∈ Finset.range (t₁ + 1), frameLen (entries.getD j 0) ≤
      ∑ j ∈ Finset.range t₂, frameLen (entries.getD j 0) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono ht)
  simp only [start1, Finset.sum_range_succ] at hle ⊢
  omega

private theorem start1_inj (entries : List ℤ) (hpos : ∀ z ∈ entries, 0 < z)
    {t₁ t₂ : Fin entries.length} (heq : start1 entries t₁.val = start1 entries t₂.val) :
    t₁ = t₂ := by
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd heq (start1_strictMono entries hpos hlt t₂.isLt).ne
  · exact absurd heq.symm (start1_strictMono entries hpos hlt t₁.isLt).ne

private theorem encIntList_length_pos (entries : List ℤ) (hent : entries ≠ [])
    (hpos : ∀ z ∈ entries, 0 < z) : 0 < (encIntList entries).length := by
  rw [← sum_frameLen_eq_length]
  have h0 := List.length_pos_of_ne_nil hent
  have hfl := (frameLen_pos_val _ (hpos _ (List.getElem_mem h0))).2
  have hle : frameLen (entries.getD 0 0) ≤
      ∑ j ∈ Finset.range entries.length, frameLen (entries.getD j 0) :=
    Finset.single_le_sum (f := fun j => frameLen (entries.getD j 0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h0)
  have h00 : entries.getD 0 0 = entries[0] := by simp [List.getD_eq_getElem?_getD, h0]
  rw [h00] at hle
  omega

private theorem sum_pIsTerm_range {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries))
    (m M : ℕ) (hm : m ≤ entries.length) (hM : M ≤ N)
    (hiff : ∀ u : Fin entries.length, 2 * k + end1 entries u.val < M ↔ u.val < m) :
    ∑ j ∈ Finset.range M, (pIsTerm x j).toNat = m := by
  have hit := pIsTerm_of_encProd_iff x entries hent hpos hx
  have hsum_eq : ∀ n, ∑ j ∈ Finset.range n, (pIsTerm x j).toNat =
      ((Finset.range n).filter fun j => pIsTerm x j = true).card := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.range_add_one, Finset.filter_insert]
      cases hb : pIsTerm x n <;> simp
  rw [hsum_eq]
  have hset : (Finset.range M).filter (fun j => pIsTerm x j = true) =
      (Finset.range m).image (fun u => 2 * k + end1 entries u) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hjM, hjT⟩
      obtain ⟨u, rfl⟩ := (hit j (hjM.trans_le hM)).mp hjT
      exact ⟨u.val, (hiff u).mp hjM, rfl⟩
    · rintro ⟨u, hum, rfl⟩
      have hu : u < entries.length := hum.trans_le hm
      have hlt : 2 * k + end1 entries u < M := (hiff ⟨u, hu⟩).mpr hum
      exact ⟨hlt, (hit _ (hlt.trans_le hM)).mpr ⟨⟨u, hu⟩, rfl⟩⟩
  have hinj : Set.InjOn (fun u => 2 * k + end1 entries u) (Finset.range m) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hu₁ hu₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd heq (Nat.add_lt_add_left
        (end1_strictMono entries hpos hlt (hu₂.trans_le hm)) (2 * k)).ne
    · exact absurd heq.symm (Nat.add_lt_add_left
        (end1_strictMono entries hpos hlt (hu₁.trans_le hm)) (2 * k)).ne
  rw [hset, Finset.card_image_of_injOn hinj, Finset.card_range]

private theorem sum_pIsTerm_eq {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) :
    (∑ j ∈ Finset.range N, (pIsTerm x j).toNat = entries.length) ∧
      ∀ t : Fin entries.length,
        ∑ j ∈ Finset.range (2 * k + end1 entries t.val), (pIsTerm x j).toNat = t.val := by
  have hN := length_ofFn_encProd_encUnary encIntList x entries hx
  have he_lt : ∀ u : Fin entries.length, 2 * k + end1 entries u.val < N := fun u => by
    have : end1 entries u.val ≤ (encIntList entries).length := by
      rw [← sum_frameLen_eq_length entries]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt u.isLt))
    omega
  refine ⟨sum_pIsTerm_range x entries hent hpos hx entries.length N le_rfl le_rfl
      (fun u => ⟨fun _ => u.isLt, fun _ => he_lt u⟩), fun t => ?_⟩
  refine sum_pIsTerm_range x entries hent hpos hx t.val (2 * k + end1 entries t.val) t.isLt.le
    (he_lt t).le fun u => ⟨fun hlt => ?_, fun hlt => ?_⟩
  · by_contra hge
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
    · rw [heq] at hlt; exact lt_irrefl _ hlt
    · have := end1_strictMono entries hpos hgt u.isLt; omega
  · have := end1_strictMono entries hpos hlt t.isLt; omega

private theorem sum_pIsTerm_start1 {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) (t : Fin entries.length) :
    ∑ j ∈ Finset.range (2 * k + start1 entries t.val), (pIsTerm x j).toNat = t.val := by
  have hN := length_ofFn_encProd_encUnary encIntList x entries hx
  have he_lt : ∀ u : Fin entries.length, 2 * k + end1 entries u.val < N := fun u => by
    have : end1 entries u.val ≤ (encIntList entries).length := by
      rw [← sum_frameLen_eq_length entries]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt u.isLt))
    omega
  have hs_le : 2 * k + start1 entries t.val ≤ N := by
    have hfl := (frameLen_pos_val _ (hpos _ (List.getElem_mem t.isLt))).2
    have he : end1 entries t.val = start1 entries t.val - 1 + frameLen entries[t.val] := by
      simp [end1, start1, Finset.sum_range_succ, List.getD_eq_getElem?_getD, t.isLt]
    have := he_lt t; omega
  refine sum_pIsTerm_range x entries hent hpos hx t.val (2 * k + start1 entries t.val) t.isLt.le
    hs_le fun u => ⟨fun hlt => ?_, fun hlt => ?_⟩
  · by_contra hge
    have hle : end1 entries t.val ≤ end1 entries u.val := by
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
      · rw [heq]
      · exact (end1_strictMono entries hpos hgt u.isLt).le
    have hfl := (frameLen_pos_val _ (hpos _ (List.getElem_mem t.isLt))).2
    have he : end1 entries t.val = start1 entries t.val - 1 + frameLen entries[t.val] := by
      simp [end1, start1, Finset.sum_range_succ, List.getD_eq_getElem?_getD, t.isLt]
    omega
  · have hle : end1 entries u.val ≤ start1 entries t.val - 1 :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
    have h1 : 1 ≤ start1 entries t.val := by simp [start1]
    omega

private theorem pIsFrame_of_encProd_iff {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) :
    ∀ s p, pIsFrame x s p = true ↔
      ∃ t : Fin entries.length,
        s = 2 * k + start1 entries t.val ∧ p = 2 * k + end1 entries t.val := by
  have hlen_pos : 0 < (encIntList entries).length := by
    rw [← sum_frameLen_eq_length]
    have h0 := List.length_pos_of_ne_nil hent
    have hfl := (frameLen_pos_val _ (hpos _ (List.getElem_mem h0))).2
    have hle : frameLen (entries.getD 0 0) ≤
        ∑ j ∈ Finset.range entries.length, frameLen (entries.getD j 0) :=
      Finset.single_le_sum (f := fun j => frameLen (entries.getD j 0))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h0)
    have h00 : entries.getD 0 0 = entries[0] := by simp [List.getD_eq_getElem?_getD, h0]
    rw [h00] at hle
    omega
  obtain ⟨h2k, hff, _, _⟩ := pFirstFalse_of_encProd x (encIntList entries) hlen_pos hx
  obtain ⟨_, _, _, hdrop⟩ :=
    (ofFn_eq_encProd_encUnary_encBits_iff x k (encIntList entries)).mp hx
  have hN := length_ofFn_encProd_encUnary encIntList x entries hx
  have he_le : ∀ t : Fin entries.length, 2 * k + end1 entries t.val < N := fun t => by
    have : end1 entries t.val ≤ (encIntList entries).length := by
      rw [← sum_frameLen_eq_length entries]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt t.isLt))
    omega
  intro s p
  rw [pIsFrame_iff_frame1 x h2k hff, ← hdrop]
  constructor
  · rintro ⟨hs2k, hsp, _, hs1, hp1, hnone⟩
    obtain ⟨t, ht1, ht2⟩ := (isFrame1_encIntList_iff entries hent hpos (s - 2 * k) (p - 2 * k)).mp
      ⟨by omega, hs1, hp1, hnone⟩
    exact ⟨t, by omega, by omega⟩
  · rintro ⟨t, rfl, rfl⟩
    obtain ⟨hsp', hs1, hp1, hnone⟩ := (isFrame1_encIntList_iff entries hent hpos
      (start1 entries t.val) (end1 entries t.val)).mpr ⟨t, rfl, rfl⟩
    have hs1' : 1 ≤ start1 entries t.val := by simp [start1]
    refine ⟨by omega, by omega, he_le t, by simpa using hs1, by simpa using hp1,
      by simpa using hnone⟩

private theorem natAbs_lt_of_size_lt {a b : ℕ} (h : a.size < b.size) : a < b := by
  have ha : a < 2 ^ a.size := Nat.size_le.mp le_rfl
  have hpow : 2 ^ a.size ≤ 2 ^ (b.size - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb : 2 ^ (b.size - 1) ≤ b := by
    by_contra hlt
    have := Nat.size_le.mpr (show b < 2 ^ (b.size - 1) by omega)
    omega
  omega

private theorem natAbs_lt_iff_msb {a b : ℕ} (hs : a.size = b.size) :
    a < b ↔ ∃ i < b.size, a.testBit i = false ∧ b.testBit i = true ∧
      ∀ j, i < j → j < b.size → a.testBit j = b.testBit j := by
  let L := b.size
  let fa : Fin L → Bool := fun j => a.testBit j.val
  let fb : Fin L → Bool := fun j => b.testBit j.val
  have hfa : (List.ofFn fa).foldr Nat.bit 0 = a := by
    rw [List.ofFn_eq_map]
    simpa [fa, ← List.map_coe_finRange_eq_range, List.map_map, Function.comp_def] using
      Nat.foldr_bit_testBit (n := a) (K := L) hs.le
  have hfb : (List.ofFn fb).foldr Nat.bit 0 = b := by
    rw [List.ofFn_eq_map]
    simpa [fb, ← List.map_coe_finRange_eq_range, List.map_map, Function.comp_def] using
      Nat.foldr_bit_testBit (n := b) (K := L) le_rfl
  conv_lhs => rw [← hfa, ← hfb]
  rw [foldr_bit_lt_iff_msb fa fb]
  exact ⟨fun ⟨i, h1, h2, h3⟩ => ⟨i.val, i.isLt, h1, h2, fun j hj1 hj2 => h3 ⟨j, hj2⟩ hj1⟩,
    fun ⟨i, hi, h1, h2, h3⟩ => ⟨⟨i, hi⟩, h1, h2, fun j hj => h3 j.val hj j.isLt⟩⟩

private theorem pLenGe_of_encProd_iff {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) (d : ℕ) :
    pLenGe x d = true ↔
      ∃ t : Fin entries.length, d ≤ 2 * (entries[t.val].natAbs.size + 1) := by
  have hpf := pIsFrame_of_encProd_iff x entries hent hpos hx
  simp only [pLenGe, pLenExists, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨d', hd', hdd', _, s, hsN, hs1, hsd, hf⟩⟩
    obtain ⟨t, rfl, hp⟩ := (hpf s (s + d')).mp hf
    have hxb := xBit_of_encProd_encIntList x entries hx t (hpos _ (List.getElem_mem t.isLt))
    refine ⟨t, by omega⟩
  · rintro ⟨t, hdt⟩
    have hxb := xBit_of_encProd_encIntList x entries hx t (hpos _ (List.getElem_mem t.isLt))
    have hf : pIsFrame x (2 * k + start1 entries t.val) (2 * k + end1 entries t.val) = true :=
      (hpf _ _).mpr ⟨t, rfl, rfl⟩
    simp only [pIsFrame, Bool.and_eq_true, decide_eq_true_eq] at hf
    rcases hf with ⟨⟨⟨⟨hs1, hsp, hpN⟩, _⟩, _⟩, _⟩
    let d' := 2 * k + end1 entries t.val - (2 * k + start1 entries t.val)
    refine ⟨by omega, d', by omega, hdt.trans hxb.1.symm.le, by omega,
      2 * k + start1 entries t.val, by omega, hs1, by omega, ?_⟩
    simpa [d', Nat.add_sub_cancel' hsp.le] using (hpf _ _).mpr ⟨t, rfl, rfl⟩

private theorem pStrictMax_of_encProd_mp {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) {s p : ℕ}
    (hsm : pStrictMax x s p = true) :
    ∃ t : Fin entries.length, s = 2 * k + start1 entries t.val ∧ p = 2 * k + end1 entries t.val ∧
      ∀ u : Fin entries.length, u ≠ t → entries[u.val] < entries[t.val] := by
  simp only [pStrictMax, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsm
  rcases hsm with ⟨⟨⟨_, hf⟩, hnl⟩, hall⟩
  obtain ⟨t, rfl, rfl⟩ := (pIsFrame_of_encProd_iff x entries hent hpos hx s p).mp hf
  have hxt := xBit_of_encProd_encIntList x entries hx t (hpos _ (List.getElem_mem t.isLt))
  have hlen : ∀ u : Fin entries.length,
      entries[u.val].natAbs.size ≤ entries[t.val].natAbs.size := by
    intro u; by_contra hgt
    have := (pLenGe_of_encProd_iff x entries hent hpos hx
      (2 * k + end1 entries t.val - (2 * k + start1 entries t.val) + 1)).mpr ⟨u, by omega⟩
    exact Bool.noConfusion (hnl.symm.trans this)
  refine ⟨t, rfl, rfl, fun u hut => ?_⟩
  rcases Nat.lt_or_eq_of_le (hlen u) with hsz_lt | hsz_eq
  · have := natAbs_lt_of_size_lt hsz_lt
    have hpu := hpos _ (List.getElem_mem u.isLt)
    have hpt := hpos _ (List.getElem_mem t.isLt); omega
  · have hxu := xBit_of_encProd_encIntList x entries hx u (hpos _ (List.getElem_mem u.isLt))
    have hfp0 := (pIsFrame_of_encProd_iff x entries hent hpos hx _ _).mpr ⟨u, rfl, rfl⟩
    have hfp := hfp0
    simp only [pIsFrame, Bool.and_eq_true, decide_eq_true_eq] at hfp
    simp only [pAllSameLenBeats, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hb := hall.2 (2 * k + start1 entries u.val) (by have := hfp.1.1.1; omega)
    have hne_s : 2 * k + start1 entries u.val ≠ 2 * k + start1 entries t.val := fun heq =>
      hut (start1_inj entries hpos (by omega))
    have hadd : 2 * k + start1 entries u.val +
        (2 * k + end1 entries t.val - (2 * k + start1 entries t.val)) =
        2 * k + end1 entries u.val := by omega
    simp only [pBeatsOrNotFrame, hne_s, show 2 * k + start1 entries u.val ≠ 0 by omega,
      decide_false, Bool.false_or, hadd, hfp.1.1.1.2.2, ↓reduceIte, hfp0, Bool.not_true,
      Bool.and_eq_true, decide_eq_true_eq, pSameLenBeats, pWinsAt, Bool.not_eq_true'] at hb
    rcases hb.2.2 with ⟨δ, hδ, h3δ, hpar, ⟨⟨_, hx1⟩, hx2⟩, hrest⟩
    let i := (δ - 3) / 2
    have hδ_eq : δ = 3 + 2 * i := by omega
    have hlt_abs : entries[u.val].natAbs < entries[t.val].natAbs :=
      (natAbs_lt_iff_msb hsz_eq).mpr ⟨i, by omega,
        (hxu.2.2.2 i (by omega)).symm.trans (by simpa [hδ_eq, ← Nat.add_assoc] using hx1),
        (hxt.2.2.2 i (by omega)).symm.trans (by simpa [hδ_eq, ← Nat.add_assoc] using hx2),
        fun j hj1 hj2 => by
          have hr : xBit x (2 * k + start1 entries u.val + (3 + 2 * j)) =
              xBit x (2 * k + start1 entries t.val + (3 + 2 * j)) :=
            hrest (3 + 2 * j) (by omega) (by omega) (by omega)
          rw [← Nat.add_assoc, ← Nat.add_assoc] at hr
          exact (hxu.2.2.2 j (by omega)).symm.trans (hr.trans (hxt.2.2.2 j hj2))⟩
    have hpu := hpos _ (List.getElem_mem u.isLt)
    have hpt := hpos _ (List.getElem_mem t.isLt); omega

private theorem pStrictMax_of_encProd_mpr {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) (t : Fin entries.length)
    (hmax : ∀ u : Fin entries.length, u ≠ t → entries[u.val] < entries[t.val]) :
    pStrictMax x (2 * k + start1 entries t.val) (2 * k + end1 entries t.val) = true := by
  have hxt := xBit_of_encProd_encIntList x entries hx t (hpos _ (List.getElem_mem t.isLt))
  have hpf := (pIsFrame_of_encProd_iff x entries hent hpos hx _ _).mpr ⟨t, rfl, rfl⟩
  have hpf' := hpf
  simp only [pIsFrame, Bool.and_eq_true, decide_eq_true_eq] at hpf'
  rcases hpf'.1.1.1 with ⟨hs1, hsp, hpN⟩
  have hsz_le : ∀ u : Fin entries.length,
      entries[u.val].natAbs.size ≤ entries[t.val].natAbs.size := fun u => by
    by_cases hut : u = t
    · exact hut ▸ le_rfl
    · have := hmax u hut
      have := hpos _ (List.getElem_mem u.isLt)
      have := hpos _ (List.getElem_mem t.isLt)
      exact Nat.size_le_size (by omega)
  have hnl :
      pLenGe x (2 * k + end1 entries t.val - (2 * k + start1 entries t.val) + 1) = false := by
    rw [Bool.eq_false_iff]
    intro hle
    obtain ⟨u, hu⟩ := (pLenGe_of_encProd_iff x entries hent hpos hx _).mp hle
    have hsu := hsz_le u
    omega
  simp only [pStrictMax, hs1, hsp, hpN, and_self, decide_true, Bool.true_and, hpf, hnl,
    Bool.not_false, pAllSameLenBeats, decide_eq_true_eq]
  intro s' hs'N
  simp only [pBeatsOrNotFrame, hs'N, hs1, hsp, hpN, and_self, decide_true, Bool.true_and,
    Bool.or_eq_true]
  by_cases hseq : s' = 2 * k + start1 entries t.val
  · simp [hseq]
  · by_cases hs0 : s' = 0
    · simp [hs0]
    · right
      split_ifs with hlt
      · rw [Bool.or_eq_true]
        by_cases hfr : pIsFrame x s'
            (s' + (2 * k + end1 entries t.val - (2 * k + start1 entries t.val))) = true
        · right
          obtain ⟨u, rfl, hp'⟩ := (pIsFrame_of_encProd_iff x entries hent hpos hx _ _).mp hfr
          have hut : u ≠ t := fun h => hseq (congrArg (fun x => 2 * k + start1 entries x.val) h)
          have hxu := xBit_of_encProd_encIntList x entries hx u (hpos _ (List.getElem_mem u.isLt))
          have hsz_eq : entries[u.val].natAbs.size = entries[t.val].natAbs.size := by omega
          have := hpos _ (List.getElem_mem u.isLt)
          have := hpos _ (List.getElem_mem t.isLt)
          obtain ⟨i, hi, ha_f, hb_t, hrest⟩ := (natAbs_lt_iff_msb hsz_eq).mp (by
            have := hmax u hut; omega : entries[u.val].natAbs < entries[t.val].natAbs)
          simp only [pSameLenBeats, pWinsAt, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_eq]
          refine ⟨⟨hs'N, hs1, hsp, hpN, hseq, hlt⟩, 3 + 2 * i, by omega, by omega, by omega,
            ⟨⟨⟨⟨hs'N, hs1, hsp, hpN, by omega, by omega, by omega, hlt⟩,
              by simpa [← Nat.add_assoc, hxu.2.2.2 i (by omega)] using ha_f⟩,
              by simpa [← Nat.add_assoc, hxt.2.2.2 i hi] using hb_t⟩, fun δ' hd1 hd2 hp' => ?_⟩⟩
          let j := (δ' - 3) / 2
          simpa [show δ' = 3 + 2 * j by omega, ← Nat.add_assoc, hxu.2.2.2 j (by omega),
            hxt.2.2.2 j (by omega)] using hrest j (by omega) (by omega)
        · left; simp [hfr]
      · simp

private theorem not_pBadFrame_of_pAnyBad_false {N s p : ℕ} {x : BitString N}
    (hnobad : pAnyBad x = false) (hs : s < N) (hp : p < N) (hbf : pBadFrame x s p = true) :
    False := by
  have hbad : pAnyBad x = true := by
    rw [pAnyBad, decide_eq_true_eq]
    simp only [pBadAtS, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨s, hs, hs, p, hp, hbf⟩
  exact Bool.noConfusion (hnobad.symm.trans hbad)

private theorem pValidCore_parse_good {N k : ℕ} (x : BitString N) (h2k : 2 * k + 1 < N)
    (hff : pFirstFalse x (2 * k) = true) (hnobad : pAnyBad x = false)
    (hux : ∀ j, 2 * k ≤ j → j < N → xBit x j = uBit ((List.ofFn x).drop (2 * k + 1)) (j - 2 * k)) :
    let u := (List.ofFn x).drop (2 * k + 1)
    ∀ s' p', s' ≤ p' → (s' = 1 ∨ IsTerm1 u (s' - 1)) → IsTerm1 u p' →
      (∀ r', s' ≤ r' → r' < p' → ¬ IsTerm1 u r') →
      s' + 4 ≤ p' ∧ uBit u (s' + 1) = false ∧ uBit u (p' - 1) = true := by
  obtain ⟨_, hshift⟩ := pIsTerm_iff_isTerm1 x h2k hff
  intro u s' p' hs'p' hs' hp' hnone
  have hu_len : ((List.ofFn x).drop (2 * k + 1)).length = N - (2 * k + 1) := by simp
  have hs1 : 1 ≤ s' := by
    rcases hs' with rfl | h
    · exact le_rfl
    · have := h.1; omega
  have hp_len : p' ≤ ((List.ofFn x).drop (2 * k + 1)).length := hp'.2.1
  have hne : s' ≠ p' := by
    intro hsp_eq
    subst hsp_eq
    have hst : pIsStart x (2 * k + s') = true := by
      simp only [pIsStart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases hs' with h1 | h
      · left
        rw [h1]
        exact hff
      · right
        have := h.1
        exact (hshift (2 * k + s' - 1) (by omega) (by omega)).mpr
          (by simpa [show 2 * k + s' - 1 - 2 * k = s' - 1 by omega] using h)
    have hpt : pIsTerm x (2 * k + s') = true :=
      (hshift (2 * k + s') (by omega) (by omega)).mpr (by simpa using hp')
    have hbf : pBadFrame x (2 * k + s') (2 * k + s') = true := by
      simp [pBadFrame, hst, hpt]
      omega
    exact not_pBadFrame_of_pAnyBad_false hnobad (by omega) (by omega) hbf
  have hsp : s' < p' := lt_of_le_of_ne hs'p' hne
  have hfr := (pIsFrame_iff_frame1 x h2k hff (2 * k + s') (2 * k + p')).mpr
    ⟨by omega, by omega, by omega, by simpa using hs', by simpa using hp',
      fun r' hr1 hr2 => hnone r' (by simpa using hr1) (by simpa using hr2)⟩
  have hnb : pGoodData x (2 * k + s') (2 * k + p') = true := by
    by_contra hng
    have hbf : pBadFrame x (2 * k + s') (2 * k + p') = true := by
      simp only [pBadFrame, show 2 * k + s' ≠ 2 * k + p' by omega, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨⟨⟨by omega, by omega, by omega⟩, hfr⟩,
        (by simp [hng] : (!pGoodData x (2 * k + s') (2 * k + p')) = true)⟩
    exact not_pBadFrame_of_pAnyBad_false hnobad (by omega) (by omega) hbf
  simp only [pGoodData, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hnb
  refine ⟨by omega, ?_, ?_⟩
  · have := hux (2 * k + s' + 1) (by omega) (by omega)
    simpa [show 2 * k + s' + 1 - 2 * k = s' + 1 by omega] using this.symm.trans hnb.1.2
  · have := hux (2 * k + p' - 1) (by omega) (by omega)
    simpa [show 2 * k + p' - 1 - 2 * k = p' - 1 by omega] using this.symm.trans hnb.2

private theorem pValidCore_parse {N k : ℕ} (x : BitString N) (h2k : 2 * k + 1 < N)
    (hff : pFirstFalse x (2 * k) = true) (hterm_end : pIsTerm x (N - 1) = true)
    (hnobad : pAnyBad x = false) :
    ∃ entries : List ℤ, entries ≠ [] ∧ (∀ z ∈ entries, 0 < z) ∧
      List.ofFn x = encProd encUnary encIntList (k, entries) := by
  let u := (List.ofFn x).drop (2 * k + 1)
  have hx_eq : List.ofFn x = encProd encUnary encBits (k, u) := by
    have hff' := hff
    simp only [pFirstFalse, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hff'
    refine (ofFn_eq_encProd_encUnary_encBits_iff x k u).mpr
      ⟨by omega, fun r hr => by simpa [xBit, r.isLt] using hff'.2 r.val hr,
       by simpa [xBit, show 2 * k < N by omega] using hff'.1.2, rfl⟩
  have hu_len : u.length = N - (2 * k + 1) := by simp [u]
  obtain ⟨_, hshift⟩ := pIsTerm_iff_isTerm1 x h2k hff
  have hux : ∀ j, 2 * k ≤ j → j < N → xBit x j = uBit u (j - 2 * k) := fun j hj hjN => by
    by_cases hjk : j = 2 * k
    · subst hjk
      simp only [pFirstFalse, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hff
      simp [uBit, hff.1.2]
    · simp [uBit, show j - 2 * k ≠ 0 by omega, u, List.getD_eq_getElem?_getD, List.getElem?_drop,
        show 2 * k + 1 + (j - 2 * k - 1) = j by omega, xBit, hjN]
  have hend : IsTerm1 u u.length := by
    simpa [hu_len, show N - 1 - 2 * k = N - (2 * k + 1) by omega] using
      (hshift (N - 1) (by omega) (by omega)).mp hterm_end
  have hgood := pValidCore_parse_good x h2k hff hnobad hux
  obtain ⟨entries, hent, hpos, hu_eq⟩ :=
    parse_encIntList_of_isTerm1 u.length u rfl (List.ne_nil_of_length_pos (by omega)) hend hgood
  refine ⟨entries, hent, hpos, ?_⟩
  simpa [encProd_apply, hu_eq] using hx_eq

/-- Soundness of the core circuit validity predicate `pValidCore`: any accepted bit-string
decodes to a valid `encProd encUnary encMaxInstance (k, a)` query. -/
private theorem pValidCore_mp {N : ℕ} (x : BitString N) (hv : pValidCore x = true) :
    ∃ (a : MaxInstance) (k : ℕ), List.ofFn x = encProd encUnary encMaxInstance (k, a) := by
  simp only [pValidCore, pValidPrefix, pTwoOrMore, pAnyBad, pUniqueMax, pStrictMaxAtS,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨k, hkN, h2k, hff⟩, hN0, hterm_end⟩, j0, hj0, hterm_j0⟩, hnobad⟩,
    s0, hs0, _, p0, _, hsm⟩
  obtain ⟨entries, hent, hpos, hx_int⟩ :=
    pValidCore_parse x h2k hff hterm_end hnobad
  obtain ⟨t0, ht0⟩ := (pIsTerm_of_encProd_iff x entries hent hpos hx_int j0 (by omega)).mp hterm_j0
  have he_len : end1 entries (entries.length - 1) = (encIntList entries).length := by
    rw [← sum_frameLen_eq_length]
    simp [end1, show entries.length - 1 + 1 = entries.length by
      have := List.length_pos_of_ne_nil hent
      omega]
  have hN_eq := length_ofFn_encProd_encUnary encIntList x entries hx_int
  have h2len : 2 ≤ entries.length := by
    have hlt_end : end1 entries t0.val < end1 entries (entries.length - 1) := by omega
    by_contra hlt
    have h1 : entries.length = 1 := by
      have := List.length_pos_of_ne_nil hent
      omega
    have ht0_eq : t0.val = 0 := by omega
    have he_eq : entries.length - 1 = 0 := by omega
    rw [ht0_eq, he_eq] at hlt_end
    exact lt_irrefl _ hlt_end
  obtain ⟨tmax, _, _, hstrict⟩ := pStrictMax_of_encProd_mp x entries hent hpos hx_int hsm
  exact ⟨⟨entries, h2len, fun i => hpos _ (List.getElem_mem i.isLt), tmax, hstrict⟩, k, hx_int⟩

private theorem pAnyBad_eq_false_of_encProd {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) :
    pAnyBad x = false := by
  have hit := pIsTerm_of_encProd_iff x entries hent hpos hx
  have hpf := pIsFrame_of_encProd_iff x entries hent hpos hx
  have hlen_pos := encIntList_length_pos entries hent hpos
  obtain ⟨_, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList entries) hlen_pos hx
  have hN := length_ofFn_encProd_encUnary encIntList x entries hx
  rw [Bool.eq_false_iff]
  intro hbad
  rw [pAnyBad, decide_eq_true_eq] at hbad
  simp only [pBadAtS, Bool.and_eq_true, decide_eq_true_eq] at hbad
  rcases hbad with ⟨s, hsN, _, p, _, hbf⟩
  by_cases hsp : s = p
  · subst hsp
    simp only [pBadFrame, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbf
    rcases hbf with ⟨⟨⟨hs1, _⟩, hstart⟩, hterm⟩
    have hterm' := hterm
    simp only [pIsTerm, pTermSpan, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hterm'
    rcases hterm' with ⟨_, _, _, ⟨⟨⟨_, _⟩, hxs⟩, _⟩⟩
    simp only [pIsStart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hstart
    have ht_idx : ∃ t : Fin entries.length, s = 2 * k + start1 entries t.val := by
      rcases hstart.2 with hff_s | htm_s
      · have hs_eq := (hff_eq (s - 1)).mp hff_s
        exact ⟨⟨0, List.length_pos_of_ne_nil hent⟩, by simp [start1]; omega⟩
      · obtain ⟨u, hu⟩ := (hit (s - 1) (by omega)).mp htm_s
        have hu1 : u.val + 1 < entries.length := by
          by_contra hge
          have hu_last : u.val + 1 = entries.length := by omega
          have hend : end1 entries u.val = (encIntList entries).length := by
            rw [← sum_frameLen_eq_length, end1, hu_last]
          omega
        exact ⟨⟨u.val + 1, hu1⟩, by simp [start1, end1] at hu ⊢; omega⟩
    obtain ⟨t, ht⟩ := ht_idx
    have hfl := (frameLen_pos_val _ (hpos _ (List.getElem_mem t.isLt))).2
    have hxb := xBit_encProd_slice x entries hx t 0 (by omega)
    simp only [delimit_eq_ofFn_bits, List.getElem_ofFn] at hxb
    rw [← ht] at hxb
    have hne0 : 0 ≠ 2 * (encIntBin entries[t.val]).length := by rw [length_encIntBin]; omega
    simp only [hne0, ↓reduceIte] at hxb
    exact Bool.noConfusion (hxs.symm.trans hxb)
  · simp only [pBadFrame, hsp, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hbf
    rcases hbf with ⟨⟨hs1, hfr⟩, hng⟩
    obtain ⟨t, rfl, rfl⟩ := (hpf s p).mp hfr
    have hxb := xBit_of_encProd_encIntList x entries hx t (hpos _ (List.getElem_mem t.isLt))
    have hsp' : 1 ≤ entries[t.val].natAbs.size :=
      Nat.size_pos.mpr (by have := hpos _ (List.getElem_mem t.isLt); omega)
    have hgd :
        pGoodData x (2 * k + start1 entries t.val) (2 * k + end1 entries t.val) = true := by
      simp only [pGoodData, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      exact ⟨⟨⟨hs1.1, by omega, hs1.2.2, by omega⟩, hxb.2.1⟩, hxb.2.2.1⟩
    exact Bool.noConfusion (hng.symm.trans hgd)

private theorem MaxInstance.entries_pos (a : MaxInstance) : ∀ z ∈ a.entries, 0 < z :=
  fun _ hz => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    exact a.pos ⟨i, hi⟩

/-- Completeness of `pValidCore`: every valid `encProd encUnary encMaxInstance (k, a)` query is
accepted by `pValidCore`. -/
private theorem pValidCore_mpr {N : ℕ} (x : BitString N) (a : MaxInstance) (k : ℕ)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a)) :
    pValidCore x = true := by
  change List.ofFn x = encProd encUnary encIntList (k, a.entries) at hx
  have h2 := a.two_le_length
  have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpos := a.entries_pos
  have hlen_pos := encIntList_length_pos a.entries hent hpos
  obtain ⟨h2k, _, hvp, _⟩ := pFirstFalse_of_encProd x (encIntList a.entries) hlen_pos hx
  have hN_eq := length_ofFn_encProd_encUnary encIntList x a.entries hx
  have hit := pIsTerm_of_encProd_iff x a.entries hent hpos hx
  have he_len : end1 a.entries (a.entries.length - 1) = (encIntList a.entries).length := by
    rw [← sum_frameLen_eq_length]
    simp [end1, show a.entries.length - 1 + 1 = a.entries.length by omega]
  have hterm_end : pIsTerm x (N - 1) = true := (hit (N - 1) (by omega)).mpr
    ⟨⟨a.entries.length - 1, by omega⟩, by dsimp only; omega⟩
  have h2m : pTwoOrMore x = true := by
    have hm := end1_strictMono a.entries hpos (show 0 < a.entries.length - 1 by omega) (by omega)
    simp only [pTwoOrMore, decide_eq_true_eq]
    exact ⟨2 * k + end1 a.entries 0, by omega, (hit _ (by omega)).mpr
      ⟨⟨0, by omega⟩, rfl⟩⟩
  have hnobad : pAnyBad x = false := pAnyBad_eq_false_of_encProd x a.entries hent hpos hx
  have huniq : pUniqueMax x = true := by
    have hsm := pStrictMax_of_encProd_mpr x a.entries hent hpos hx a.maxIdx a.strict_max
    have hpf := hsm
    simp only [pStrictMax, Bool.and_eq_true, decide_eq_true_eq] at hpf
    simp only [pUniqueMax, pStrictMaxAtS, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨2 * k + start1 a.entries a.maxIdx.val, by omega, ⟨hpf.1.1.1.1, by omega⟩,
      2 * k + end1 a.entries a.maxIdx.val, hpf.1.1.1.2.2, hsm⟩
  simp [pValidCore, hvp, show 0 < N by omega, hterm_end, h2m, hnobad, huniq]

private theorem pLeB_eq_size_iff (B : ℕ) {N k : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encProd encUnary encIntList (k, a.entries)) (t : Fin a.entries.length)
    (hs1 : 1 ≤ 2 * k + start1 a.entries t.val)
    (hsp : 2 * k + start1 a.entries t.val < 2 * k + end1 a.entries t.val)
    (hpN : 2 * k + end1 a.entries t.val < N) (heq : a.entries[t.val].natAbs.size = B.size) :
    pLeB B x (2 * k + start1 a.entries t.val) (2 * k + end1 a.entries t.val) = true ↔
      a.entries[t.val] ≤ (B : ℤ) := by
  have hxb := xBit_of_encProd_encIntList x a.entries hx t (a.pos t)
  have heq2 : 2 * (a.entries[t.val].natAbs.size + 1) = 2 * (B.size + 1) := by omega
  have hBL : B < 2 ^ B.size := Nat.size_le.mp le_rfl
  let fa : Fin B.size → Bool := fun j => a.entries[t.val].natAbs.testBit j.val
  have hfa : (List.ofFn fa).foldr Nat.bit 0 = a.entries[t.val].natAbs := by
    rw [List.ofFn_eq_map]
    simpa [fa, ← List.map_coe_finRange_eq_range, List.map_map, Function.comp_def] using
      Nat.foldr_bit_testBit (n := a.entries[t.val].natAbs) (K := B.size) heq.le
  have hle_iff := foldr_bit_le_const_iff fa B hBL
  rw [hfa] at hle_iff
  have heqb : pEqB B x (2 * k + start1 a.entries t.val) (2 * k + end1 a.entries t.val) = true ↔
      ∀ j : Fin B.size, fa j = B.testBit j.val := by
    simp only [pEqB, hs1, hsp, hpN, hxb.1, heq2, and_self, decide_true, Bool.true_and,
      decide_eq_true_eq]
    exact ⟨fun h j => by
        simpa [fa, ← Nat.add_assoc, hxb.2.2.2 j.val (by omega)] using h j.val j.isLt,
      fun h j hj => by
        simpa [← Nat.add_assoc, hxb.2.2.2 j (by omega)] using h ⟨j, hj⟩⟩
  have hltb : (∃ d < B.size, pLtBAt B x (2 * k + start1 a.entries t.val)
      (2 * k + end1 a.entries t.val) d = true) ↔
      ∃ d : Fin B.size, fa d = false ∧ B.testBit d.val = true ∧
        ∀ j : Fin B.size, d < j → fa j = B.testBit j.val := by
    simp only [pLtBAt, hs1, hsp, hpN, hxb.1, heq2, true_and, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · rintro ⟨d, hd, ⟨⟨⟨_, hdb⟩, hfd⟩, hrest⟩⟩
      refine ⟨⟨d, hd⟩, by simpa [fa, ← Nat.add_assoc, hxb.2.2.2 d (by omega)] using hfd, hdb,
        fun j hj => ?_⟩
      have hj' : d < j.val := hj
      simpa [fa, show d + (j.val - d) = j.val by omega, ← Nat.add_assoc,
        hxb.2.2.2 j.val (by omega)] using hrest (j.val - d) (by omega) (by omega)
    · rintro ⟨d, hfd, hdb, hrest⟩
      refine ⟨d.val, d.isLt, ⟨⟨⟨d.isLt, hdb⟩, ?_⟩, fun j hj2 hj1 => ?_⟩⟩
      · simpa [← Nat.add_assoc, hxb.2.2.2 d.val (by omega)] using hfd
      · simpa [← Nat.add_assoc, hxb.2.2.2 (d.val + j) (by omega)] using
          hrest ⟨d.val + j, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
  have hres : pLeB B x (2 * k + start1 a.entries t.val)
      (2 * k + end1 a.entries t.val) = true ↔ a.entries[t.val].natAbs ≤ B := by
    simp only [pLeB, hs1, hsp, hpN, hxb.1, heq2, and_self, decide_true, Bool.true_and,
      show ¬ 2 * (B.size + 1) < 2 * (B.size + 1) by omega, decide_false, Bool.false_or,
      Bool.or_eq_true, decide_eq_true_eq, heqb, hltb]
    exact hle_iff.symm
  rw [hres]
  clear hfa
  have hpt : 0 < a.entries[t.val] := a.pos t
  omega

private theorem pLeB_of_encProd_iff (B : ℕ) {N k : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a)) (t : Fin a.entries.length) :
    pLeB B x (2 * k + start1 a.entries t.val) (2 * k + end1 a.entries t.val) = true ↔
      a.entries[t.val] ≤ (B : ℤ) := by
  change List.ofFn x = encProd encUnary encIntList (k, a.entries) at hx
  have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by have := a.two_le_length; omega)
  have hpos := a.entries_pos
  have hfr := (pIsFrame_of_encProd_iff x a.entries hent hpos hx _ _).mpr ⟨t, rfl, rfl⟩
  simp only [pIsFrame, Bool.and_eq_true, decide_eq_true_eq] at hfr
  rcases hfr.1.1.1 with ⟨hs1, hsp, hpN⟩
  have hxb := xBit_of_encProd_encIntList x a.entries hx t (a.pos t)
  have hpt : 0 < a.entries[t.val] := a.pos t
  rcases lt_trichotomy a.entries[t.val].natAbs.size B.size with hlt | heq | hgt
  · have hnat : a.entries[t.val].natAbs < B := natAbs_lt_of_size_lt hlt
    have hlhs :
        pLeB B x (2 * k + start1 a.entries t.val) (2 * k + end1 a.entries t.val) = true := by
      simp only [pLeB, hs1, hsp, hpN, hxb.1,
        show 2 * (a.entries[t.val].natAbs.size + 1) < 2 * (B.size + 1) by omega,
        and_self, decide_true, Bool.true_and, Bool.true_or]
    exact ⟨fun _ => by omega, fun _ => hlhs⟩
  · exact pLeB_eq_size_iff B x a hx t hs1 hsp hpN heq
  · have hBL : B < 2 ^ B.size := Nat.size_le.mp le_rfl
    have ha_ge : 2 ^ B.size ≤ a.entries[t.val].natAbs := by
      have hpow : 2 ^ B.size ≤ 2 ^ (a.entries[t.val].natAbs.size - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have ha : 2 ^ (a.entries[t.val].natAbs.size - 1) ≤ a.entries[t.val].natAbs := by
        by_contra hnot
        have := Nat.size_le.mpr
          (show a.entries[t.val].natAbs < 2 ^ (a.entries[t.val].natAbs.size - 1) by omega)
        omega
      omega
    have hfalse :
        pLeB B x (2 * k + start1 a.entries t.val) (2 * k + end1 a.entries t.val) = false := by
      simp only [pLeB, hs1, hsp, hpN, hxb.1, and_self, decide_true, Bool.true_and,
        decide_eq_false (show ¬ 2 * (a.entries[t.val].natAbs.size + 1) < 2 * (B.size + 1) by omega),
        decide_eq_false (show ¬ 2 * (a.entries[t.val].natAbs.size + 1) = 2 * (B.size + 1) by omega),
        Bool.false_and, Bool.or_self]
    exact ⟨fun h => absurd (hfalse.symm.trans h) Bool.noConfusion, fun _ => by omega⟩

private theorem pAnyBadB_of_encProd_iff (B : ℕ) {N k : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a)) :
    (!pAnyBadB B x) = true ↔ ∀ i : Fin a.entries.length, a.entries[i] ≤ B := by
  have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
  have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by have := a.two_le_length; omega)
  have hpos := a.entries_pos
  have hpf := pIsFrame_of_encProd_iff x a.entries hent hpos hx'
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · intro hnobad i
    by_contra hgt
    have hfr := (hpf _ _).mpr ⟨i, rfl, rfl⟩
    have hfr' := hfr
    simp only [pIsFrame, Bool.and_eq_true, decide_eq_true_eq] at hfr'
    rcases hfr'.1.1.1 with ⟨hs1, hsp, hpN⟩
    have hle := Bool.eq_false_iff.mpr fun h => hgt ((pLeB_of_encProd_iff B x a hx i).mp h)
    have hbf : pBadFrameB B x (2 * k + start1 a.entries i.val)
        (2 * k + end1 a.entries i.val) = true := by
      simp only [pBadFrameB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      exact ⟨⟨⟨hs1, hsp, hpN⟩, hfr⟩, hle⟩
    have hbad : pAnyBadB B x = true := by
      rw [pAnyBadB, decide_eq_true_eq]
      simp only [pBadBAtS, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨_, by omega, by omega, _, hpN, hbf⟩
    exact hnobad hbad
  · intro hle hbad
    rw [pAnyBadB, decide_eq_true_eq] at hbad
    simp only [pBadBAtS, pBadFrameB, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hbad
    rcases hbad with ⟨s, _, _, p, _, ⟨⟨_, hfr⟩, hnot⟩⟩
    obtain ⟨i, rfl, rfl⟩ := (hpf s p).mp hfr
    exact Bool.noConfusion (hnot.symm.trans ((pLeB_of_encProd_iff B x a hx i).mpr (hle i)))

private theorem valid_eval {N : ℕ} (x : BitString N) :
    evalL .valid 21 N x 0 0 0 0 = true ↔
      ∃ (a : MaxInstance) (k : ℕ), List.ofFn x = encBitQuery encMaxInstance (k, a) := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte, Bool.and_true]
  exact ⟨pValidCore_mp x, fun ⟨a, k, hx⟩ => pValidCore_mpr x a k hx⟩

private theorem validB_eval (B : ℕ) {N : ℕ} (x : BitString N) :
    evalL (.validB B) 21 N x 0 0 0 0 = true ↔
      ∃ (a : BoundedMaxInstance B) (k : ℕ),
        List.ofFn x = encBitQuery (encBoundedMaxInstance B) (k, a) := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte, Bool.and_true, Bool.and_eq_true]
  constructor
  · rintro ⟨hv, hb⟩
    obtain ⟨a, k, hx⟩ := pValidCore_mp x hv
    exact ⟨⟨a, (pAnyBadB_of_encProd_iff B x a hx).mp hb⟩, k, hx⟩
  · rintro ⟨a, k, hx⟩
    have hx' : List.ofFn x = encProd encUnary encMaxInstance (k, a.toMaxInstance) := hx
    exact ⟨pValidCore_mpr x a.toMaxInstance k hx',
      (pAnyBadB_of_encProd_iff B x a.toMaxInstance hx').mpr a.le_bound⟩

private theorem shape_eval_aux {N : ℕ} (x : BitString N) (a : MaxInstance) (k : ℕ)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a)) :
    decide (∃ j < N, pShapeQ x j = true) = true ↔ k < a.entries.length := by
  have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
  have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by have := a.two_le_length; omega)
  have hpos := a.entries_pos
  have hlen_pos := encIntList_length_pos a.entries hent hpos
  obtain ⟨h2k, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries) hlen_pos hx'
  have hsum := (sum_pIsTerm_eq x a.entries hent hpos hx').1
  simp only [pShapeQ, pCountGe, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, _, ⟨⟨_, hff⟩, _, hge⟩⟩
    obtain rfl : j = k := by have := (hff_eq (2 * j)).mp hff; omega
    omega
  · intro hk
    refine ⟨k, by omega, ⟨⟨h2k, (hff_eq (2 * k)).mpr rfl⟩, ⟨le_rfl, by omega⟩, by omega⟩⟩

private theorem shape_eval {N : ℕ} (x : BitString N) :
    evalL .shape 21 N x 0 0 0 0 = true ↔
      ∃ (a : MaxInstance) (k : ℕ),
        List.ofFn x = encBitQuery encMaxInstance (k, a) ∧ k < a.entries.length := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte, Bool.and_eq_true]
  constructor
  · rintro ⟨hv, hsh⟩
    obtain ⟨a, k, hx⟩ := pValidCore_mp x hv
    exact ⟨a, k, hx, (shape_eval_aux x a k hx).mp hsh⟩
  · rintro ⟨a, k, hx, hk⟩
    exact ⟨pValidCore_mpr x a k hx, (shape_eval_aux x a k hx).mpr hk⟩

private theorem shapeB_eval (B : ℕ) {N : ℕ} (x : BitString N) :
    evalL (.shapeB B) 21 N x 0 0 0 0 = true ↔
      ∃ (a : BoundedMaxInstance B) (k : ℕ),
        List.ofFn x = encBitQuery (encBoundedMaxInstance B) (k, a) ∧ k < a.entries.length := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hv, hb⟩, hsh⟩
    obtain ⟨a, k, hx⟩ := pValidCore_mp x hv
    exact ⟨⟨a, (pAnyBadB_of_encProd_iff B x a hx).mp hb⟩, k, hx, (shape_eval_aux x a k hx).mp hsh⟩
  · rintro ⟨a, k, hx, hk⟩
    have hx' : List.ofFn x = encProd encUnary encMaxInstance (k, a.toMaxInstance) := hx
    exact ⟨⟨pValidCore_mpr x a.toMaxInstance k hx',
      (pAnyBadB_of_encProd_iff B x a.toMaxInstance hx').mpr a.le_bound⟩,
      (shape_eval_aux x a.toMaxInstance k hx').mpr hk⟩

private theorem encRat_two_three_len {q : ℚ} (hq : q = 2 ∨ q = 3) : (encRat q).length = 8 := by
  have h2 : (encRat 2).length = 8 := by
    have hlen := congrArg List.length delimit_encRat_two
    rw [length_delimit] at hlen
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  have h3 : (encRat 3).length = 8 := by
    have hlen := congrArg List.length delimit_encRat_three
    rw [length_delimit] at hlen
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  rcases hq with rfl | rfl <;> assumption

private theorem encRatList_rescaled_length (a : MaxInstance) :
    (encRatList (List.ofFn (rescaledMaxParams a))).length = 17 * a.entries.length := by
  have hlen := length_encList_of_forall encRat (List.ofFn (rescaledMaxParams a))
    (k := 8) fun q hq => by
    simp only [List.mem_ofFn, rescaledMaxParams] at hq
    obtain ⟨i, rfl⟩ := hq
    apply encRat_two_three_len; by_cases h : i = a.maxIdx <;> simp [h]
  simpa [encRatList, Nat.mul_comm] using hlen

private theorem delimit_encRat_three_bit (r : ℕ) (hr : r < 17) :
    (delimit (encRat 3))[r]'(by
        have hlen : (delimit (encRat 3)).length = 17 := by
          rw [delimit_encRat_three]
          rfl
        exact hlen.symm ▸ hr) =
      (if r = 7 then true else decide (delimit2BitNat r = 1)) := by
  have h : ∀ i : Fin 17, [true, true, true, false, true, true, true, true,
      true, true, true, true, true, false, true, true, false][i.val] =
      (if i.val = 7 then true else decide (delimit2BitNat i.val = 1)) := by
    intro i
    fin_cases i <;> rfl
  have hlen : (delimit (encRat 3)).length = 17 := by
    rw [delimit_encRat_three]
    rfl
  have hd := congrArg (fun l : List Bool => l[r]?) delimit_encRat_three
  rw [List.getElem?_eq_getElem (hlen.symm ▸ hr),
    List.getElem?_eq_getElem (by exact hr), Option.some.injEq] at hd
  exact hd.trans (h ⟨r, hr⟩)

private theorem delimit_encRat_two_bit (r : ℕ) (hr : r < 17) :
    (delimit (encRat 2))[r]'(by
        have hlen : (delimit (encRat 2)).length = 17 := by
          rw [delimit_encRat_two]
          rfl
        exact hlen.symm ▸ hr) =
      (if r = 7 then false else decide (delimit2BitNat r = 1)) := by
  have h : ∀ i : Fin 17, [true, true, true, false, true, true, true, false,
      true, true, true, true, true, false, true, true, false][i.val] =
      (if i.val = 7 then false else decide (delimit2BitNat i.val = 1)) := by
    intro i
    fin_cases i <;> rfl
  have hlen : (delimit (encRat 2)).length = 17 := by
    rw [delimit_encRat_two]
    rfl
  have hd := congrArg (fun l : List Bool => l[r]?) delimit_encRat_two
  rw [List.getElem?_eq_getElem (hlen.symm ▸ hr),
    List.getElem?_eq_getElem (by exact hr), Option.some.injEq] at hd
  exact hd.trans (h ⟨r, hr⟩)

private theorem encRatList_rescaled_getElem?_iff (a : MaxInstance) (k : ℕ) :
    (encRatList (List.ofFn (rescaledMaxParams a)))[k]? = some true ↔
      k / 17 < a.entries.length ∧
        if k % 17 = 7 then k / 17 = a.maxIdx.val else delimit2BitNat (k % 17) = 1 := by
  have hget := getElem?_encList_of_forall encRat (List.ofFn (rescaledMaxParams a)) (k := 8)
    (fun q hq => by
      simp only [List.mem_ofFn, rescaledMaxParams] at hq
      obtain ⟨i, rfl⟩ := hq; apply encRat_two_three_len; by_cases h : i = a.maxIdx <;> simp [h]) k
  simp only [show 2 * 8 + 1 = 17 by omega] at hget
  rw [hget]
  by_cases hlt : k / 17 < a.entries.length
  · rw [List.getElem?_ofFn, dite_eq_left (by simpa using hlt), Option.bind_some]
    have hr : k % 17 < 17 := Nat.mod_lt _ (by omega)
    simp only [rescaledMaxParams]
    by_cases hidx : (⟨k / 17, hlt⟩ : Fin a.entries.length) = a.maxIdx
    · have hid : k / 17 = a.maxIdx.val := congrArg Fin.val hidx
      rw [ite_eq_left hidx, List.getElem?_eq_getElem (by
          rw [delimit_encRat_three]
          simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd]
          exact hr),
        Option.some.injEq, delimit_encRat_three_bit _ hr]
      split_ifs with h7
      · simp [hid]
      · simp only [decide_eq_true_eq, hlt, true_and]
    · have hid : k / 17 ≠ a.maxIdx.val := fun h => hidx (Fin.ext h)
      rw [ite_eq_right hidx, List.getElem?_eq_getElem (by
          rw [delimit_encRat_two]
          simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd]
          exact hr),
        Option.some.injEq, delimit_encRat_two_bit _ hr]
      split_ifs with h7
      · simp [hid]
      · simp only [decide_eq_true_eq, hlt, true_and]
  · simp [hlt]

private theorem rescaledMaxHit_iff {N : ℕ} (x : BitString N) (a : MaxInstance) (k : ℕ)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a))
    (t : ℕ) (ht : t < a.entries.length) :
    pRescaledMaxHit x t = true ↔ t = a.maxIdx.val := by
  have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
  have h2 := a.two_le_length
  have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpos := a.entries_pos
  have hN_eq := length_ofFn_encProd_encUnary encIntList x a.entries hx'
  have he_lt : ∀ u : Fin a.entries.length, 2 * k + end1 a.entries u.val < N := fun u => by
    have : end1 a.entries u.val ≤ (encIntList a.entries).length := by
      rw [← sum_frameLen_eq_length]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt u.isLt))
    omega
  have hsum := (sum_pIsTerm_eq x a.entries hent hpos hx').2
  simp only [pRescaledMaxHit, pMaxTermCountEq, pMaxTerm, pCountEq, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, p, hpN, ⟨⟨_, s, _, _, hsm⟩, ⟨_, _⟩, hcnt⟩⟩
    obtain ⟨u, rfl, rfl, hmax_u⟩ := pStrictMax_of_encProd_mp x a.entries hent hpos hx' hsm
    have hu_eq : u = a.maxIdx := by
      by_contra hne
      have h1 := a.strict_max u hne
      have h2 := hmax_u a.maxIdx (Ne.symm hne)
      change a.entries[u.val] < a.entries[a.maxIdx.val] at h1
      omega
    rw [hsum u, hu_eq] at hcnt
    exact hcnt
  · rintro rfl
    have hsm := pStrictMax_of_encProd_mpr x a.entries hent hpos hx' a.maxIdx a.strict_max
    have hfr := (pIsFrame_of_encProd_iff x a.entries hent hpos hx' _ _).mpr ⟨a.maxIdx, rfl, rfl⟩
    simp only [pIsFrame, Bool.and_eq_true, decide_eq_true_eq] at hfr
    have ht_lt : a.maxIdx.val < N := by
      have := length_le_encIntList a.entries hpos
      omega
    refine ⟨ht_lt, 2 * k + end1 a.entries a.maxIdx.val, he_lt a.maxIdx,
      ⟨⟨⟨he_lt a.maxIdx, ht_lt⟩, he_lt a.maxIdx, 2 * k + start1 a.entries a.maxIdx.val, by omega,
        hsm⟩, ⟨(he_lt a.maxIdx).le, ht_lt⟩, (hsum a.maxIdx).symm⟩⟩

private theorem rescaledLen_eval {N : ℕ} (x : BitString N) :
    evalL .rescaledLen 21 N x 0 0 0 0 = true ↔
      ∃ (a : MaxInstance) (k : ℕ), List.ofFn x = encBitQuery encMaxInstance (k, a) ∧
        k < (encRatList (List.ofFn (rescaledMaxParams a))).length := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte, Bool.and_eq_true]
  constructor
  · rintro ⟨hv, hrl⟩
    obtain ⟨a, k, hx⟩ := pValidCore_mp x hv
    have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
    have h2 := a.two_le_length
    have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hpos := a.entries_pos
    have hlen_pos := encIntList_length_pos a.entries hent hpos
    obtain ⟨_, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries) hlen_pos hx'
    have hsum := (sum_pIsTerm_eq x a.entries hent hpos hx').1
    simp only [decide_eq_true_eq, pRescaledLenQ, pCountGe, Bool.and_eq_true] at hrl
    rcases hrl with ⟨j, _, ⟨⟨_, hff⟩, _, hge⟩⟩
    have hjk : j = k := by
      have := (hff_eq (2 * j)).mp hff
      omega
    subst j
    rw [hsum] at hge
    refine ⟨a, k, hx, ?_⟩
    rw [encRatList_rescaled_length]
    omega
  · rintro ⟨a, k, hx, hk⟩
    rw [encRatList_rescaled_length] at hk
    have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
    have h2 := a.two_le_length
    have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hpos := a.entries_pos
    have hlen_pos := encIntList_length_pos a.entries hent hpos
    obtain ⟨h2k, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries) hlen_pos hx'
    have hsum := (sum_pIsTerm_eq x a.entries hent hpos hx').1
    refine ⟨pValidCore_mpr x a k hx, ?_⟩
    simp only [decide_eq_true_eq, pRescaledLenQ, pCountGe, Bool.and_eq_true]
    exact ⟨k, by omega, ⟨⟨h2k, (hff_eq (2 * k)).mpr rfl⟩, ⟨le_rfl, by omega⟩, by omega⟩⟩

private theorem rescaledBit_eval {N : ℕ} (x : BitString N) :
    evalL .rescaledBit 21 N x 0 0 0 0 = true ↔
      ∃ (a : MaxInstance) (k : ℕ), List.ofFn x = encBitQuery encMaxInstance (k, a) ∧
        (encRatList (List.ofFn (rescaledMaxParams a)))[k]? = some true := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte, Bool.and_eq_true]
  constructor
  · rintro ⟨hv, hrb⟩
    obtain ⟨a, k, hx⟩ := pValidCore_mp x hv
    have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
    have h2 := a.two_le_length
    have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hpos := a.entries_pos
    have hsum := (sum_pIsTerm_eq x a.entries hent hpos hx').1
    have hlen_pos := encIntList_length_pos a.entries hent hpos
    obtain ⟨_, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries) hlen_pos hx'
    simp only [decide_eq_true_eq, pRescaledBitQ, pCountGe, Bool.and_eq_true] at hrb
    rcases hrb with ⟨j, _, ⟨⟨⟨_, hff⟩, _, hge⟩, hbit⟩⟩
    have hjk : j = k := by
      have := (hff_eq (2 * j)).mp hff
      omega
    subst j
    have hkt : k / 17 < a.entries.length := by omega
    refine ⟨a, k, hx, (encRatList_rescaled_getElem?_iff a k).mpr ⟨hkt, ?_⟩⟩
    split_ifs with h7
    · simp only [h7, ↓reduceIte] at hbit
      exact (rescaledMaxHit_iff x a k hx (k / 17) hkt).mp hbit
    · simpa [h7] using hbit
  · rintro ⟨a, k, hx, hb⟩
    rw [encRatList_rescaled_getElem?_iff] at hb
    rcases hb with ⟨hkt, hbit⟩
    have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
    have h2 := a.two_le_length
    have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hpos := a.entries_pos
    have hlen_pos := encIntList_length_pos a.entries hent hpos
    obtain ⟨h2k, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries) hlen_pos hx'
    have hsum := (sum_pIsTerm_eq x a.entries hent hpos hx').1
    refine ⟨pValidCore_mpr x a k hx, ?_⟩
    simp only [decide_eq_true_eq, pRescaledBitQ, pCountGe, Bool.and_eq_true]
    refine ⟨k, by omega, ⟨⟨⟨h2k, (hff_eq (2 * k)).mpr rfl⟩, ⟨le_rfl, by omega⟩, by omega⟩, ?_⟩⟩
    split_ifs with h7
    · simp only [h7, ↓reduceIte] at hbit
      exact (rescaledMaxHit_iff x a k hx (k / 17) hkt).mpr hbit
    · simpa [h7] using hbit

private def ratFrameLen (z : ℤ) : ℕ := 2 * frameLen z + 3

private def ratStart (entries : List ℤ) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range t, ratFrameLen (entries.getD j 0)

private def ratEnd (entries : List ℤ) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (t + 1), ratFrameLen (entries.getD j 0)

private theorem encRat_intCast_eq (z : ℤ) :
    encRat (z : ℚ) = delimit (encIntBin z) ++ [true] := by
  have hnum : (z : ℚ).num = z := Rat.num_intCast z
  have hden : (z : ℚ).den = 1 := Rat.den_intCast z
  simp only [encRat_apply, encRatData, encProd_apply, hnum, hden, encNat_apply,
    show (1 : ℕ).bits = [true] from rfl]

private theorem length_delimit_encRat_intCast (z : ℤ) :
    (delimit (encRat (z : ℚ))).length = ratFrameLen z := by
  rw [length_delimit, encRat_intCast_eq, List.length_append, List.length_singleton]
  simp [ratFrameLen, frameLen]
  omega

private theorem encRatList_maxParams_eq_map (a : MaxInstance) :
    encRatList (List.ofFn (maxParams a)) = encRatList (a.entries.map fun z : ℤ => (z : ℚ)) := by
  congr 1; exact List.ext_getElem (by simp) fun i _ _ => by simp [maxParams]

private theorem sum_ratFrameLen_eq_length (entries : List ℤ) :
    ∑ j ∈ Finset.range entries.length, ratFrameLen (entries.getD j 0) =
      (encRatList (entries.map fun z : ℤ => (z : ℚ))).length := by
  induction entries with
  | nil => rfl
  | cons z rest ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, encRatList, encList_cons,
      List.length_append, length_delimit_encRat_intCast]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    simp only [encRatList] at ih
    omega

private theorem encRatList_maxParams_length (a : MaxInstance) :
    (encRatList (List.ofFn (maxParams a))).length =
      2 * (encIntList a.entries).length + 3 * a.entries.length := by
  rw [encRatList_maxParams_eq_map, ← sum_ratFrameLen_eq_length, ← sum_frameLen_eq_length]
  simp only [ratFrameLen, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  rw [← Finset.mul_sum]; ring

private theorem ratStart_eq_start1 (entries : List ℤ) (t : ℕ) :
    ratStart entries t = 2 * (start1 entries t - 1) + 3 * t := by
  simp only [ratStart, start1, Nat.add_sub_cancel, ratFrameLen, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]
  ring

private theorem encRatList_maxParams_getElem?_slice (entries : List ℤ) (t : Fin entries.length)
    (r : ℕ) (hr : r < ratFrameLen entries[t.val]) :
    (encRatList (entries.map fun z : ℤ => (z : ℚ)))[ratStart entries t.val + r]? =
      some ((delimit (encRat (entries[t.val] : ℚ)))[r]'(by
        rw [length_delimit_encRat_intCast]; exact hr)) := by
  induction entries with
  | nil => exact t.elim0
  | cons z rest ih =>
    cases t using Fin.cases with
    | zero =>
      simp only [ratStart, Fin.val_zero, Finset.range_zero, Finset.sum_empty, zero_add,
        List.getElem_cons_zero, List.map_cons, encRatList, encList_cons]
      have hr' : r < (delimit (encRat (z : ℚ))).length := by
        rw [length_delimit_encRat_intCast]; exact hr
      rw [List.getElem?_append_left hr', List.getElem?_eq_getElem hr']
    | succ t =>
      have hstart : ratStart (z :: rest) t.succ.val = ratFrameLen z + ratStart rest t.val := by
        simp only [ratStart, Fin.val_succ, Finset.sum_range_succ', List.getD_cons_zero,
          List.getD_cons_succ]
        omega
      have hsub : ratFrameLen z + (ratStart rest t.val + r) -
          (delimit (encRat (z : ℚ))).length = ratStart rest t.val + r := by
        rw [length_delimit_encRat_intCast]; omega
      rw [hstart, Nat.add_assoc, List.map_cons, encRatList, encList_cons,
        List.getElem?_append_right (by
          rw [length_delimit_encRat_intCast]; exact Nat.le_add_right _ _),
        hsub]
      simpa [encRatList] using ih t hr

private theorem ratStart_find_interval (entries : List ℤ) (hent : entries ≠ [])
    (k : ℕ) (hk : k < (encRatList (entries.map fun z : ℤ => (z : ℚ))).length) :
    ∃ t : Fin entries.length, ratStart entries t.val ≤ k ∧ k < ratEnd entries t.val := by
  have hlen : 0 < entries.length := List.length_pos_of_ne_nil hent
  let S : Finset ℕ := (Finset.range entries.length).filter fun t => k < ratEnd entries t
  have hlast : entries.length - 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [ratEnd, show entries.length - 1 + 1 = entries.length by omega, sum_ratFrameLen_eq_length]
    exact hk
  let t := S.min' ⟨entries.length - 1, hlast⟩
  have ht_mem := Finset.mem_filter.mp (Finset.min'_mem S ⟨entries.length - 1, hlast⟩)
  have ht_lt : t < entries.length := Finset.mem_range.mp ht_mem.1
  refine ⟨⟨t, ht_lt⟩, ?_, ht_mem.2⟩
  rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
  · simp [ratStart, ht0]
  · have hnot : ¬ k < ratEnd entries (t - 1) := fun hlt =>
      Nat.not_lt.mpr (Finset.min'_le S (t - 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by omega), hlt⟩)) (by omega)
    simp only [ratStart, ratEnd, show t - 1 + 1 = t by omega] at hnot ⊢
    omega

private theorem boundedBit_delimit_bit {N k : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encProd encUnary encIntList (k, a.entries))
    (u : Fin a.entries.length) (off : ℕ) (hoff : off < ratFrameLen a.entries[u.val]) :
    (delimit (encRat (a.entries[u.val] : ℚ)))[off]'(by
        rw [length_delimit_encRat_intCast]; exact hoff) =
      (if off < 2 * frameLen a.entries[u.val] then
        (if off % 2 = 1 then xBit x (2 * k + start1 a.entries u.val + off / 2) else true)
       else if off < 2 * frameLen a.entries[u.val] + 2 then true else false) := by
  have hd := congrArg (fun l : List Bool => l[off]?)
    (delimit_eq_ofFn_bits (w := encRat (a.entries[u.val] : ℚ)))
  rw [List.getElem?_eq_getElem (by rw [length_delimit_encRat_intCast]; exact hoff),
    List.getElem?_eq_getElem (by
      simp only [List.length_ofFn, encRat_intCast_eq, List.length_append, List.length_singleton]
      simp only [ratFrameLen, frameLen] at hoff ⊢; omega),
    Option.some.injEq] at hd
  rw [hd]
  simp only [List.getElem_ofFn, Fin.val_cast, encRat_intCast_eq, List.length_append,
    List.length_singleton]
  have hfl_len : (delimit (encIntBin a.entries[u.val])).length = frameLen a.entries[u.val] := rfl
  rw [hfl_len]
  have hxb := fun q (hq : q < frameLen a.entries[u.val]) => xBit_encProd_slice x a.entries hx u q hq
  simp only [ratFrameLen] at hoff
  by_cases h1 : off = 2 * (frameLen a.entries[u.val] + 1)
  · simp only [h1,
      show ¬ 2 * (frameLen a.entries[u.val] + 1) < 2 * frameLen a.entries[u.val] by omega,
      show ¬ 2 * (frameLen a.entries[u.val] + 1) < 2 * frameLen a.entries[u.val] + 2 by omega,
      ↓reduceIte]
  by_cases h2 : off % 2 = 0
  · have h4 : off < 2 * frameLen a.entries[u.val] + 2 := by omega
    simp only [h1, h2, h4, show (0 = 1) ↔ False by decide, ↓reduceIte, ite_self]
  by_cases h3 : off < 2 * frameLen a.entries[u.val]
  · have hodd : off % 2 = 1 := by omega
    have hq := hxb (off / 2) (by omega)
    simp only [h1, h3, hodd, show (1 = 0) ↔ False by decide, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (hfl_len.symm ▸ (by omega)),
      List.getElem?_eq_getElem (hfl_len.symm ▸ (by omega)), Option.getD_some]
    exact hq.symm
  · have h4 : off < 2 * frameLen a.entries[u.val] + 2 := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, show off / 2 = frameLen a.entries[u.val] by omega,
      List.getElem?_append_right hfl_len.le, hfl_len, Nat.sub_self]
    rfl

/-- Soundness of the cell-extraction predicate `pBoundedBitCell` for bounded `MAX`
parameters. -/
private theorem boundedBit_cell_mp {N k : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a))
    (h : ∃ s < N, ∃ p < N, ∃ t < N, pBoundedBitCell x k s p t = true) :
    (encRatList (List.ofFn (maxParams a)))[k]? = some true := by
  have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
  have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by have := a.two_le_length; omega)
  have hpos := a.entries_pos
  rcases h with ⟨s, _, p, _, t, _, hcell⟩
  simp only [pBoundedBitCell, Bool.and_eq_true, decide_eq_true_eq] at hcell
  rcases hcell with ⟨⟨⟨⟨_, _, _, _, hoff_lo, hoff_hi⟩, hfr⟩, hcnt⟩, hbit⟩
  obtain ⟨u, rfl, rfl⟩ := (pIsFrame_of_encProd_iff x a.entries hent hpos hx' s p).mp hfr
  simp only [pCountEq, Bool.and_eq_true, decide_eq_true_eq] at hcnt
  obtain rfl : t = u.val := by
    rw [sum_pIsTerm_start1 x a.entries hent hpos hx' u] at hcnt
    exact hcnt.2
  have hfl := (frameLen_pos_val _ (hpos _ (List.getElem_mem u.isLt))).1
  have hxb := xBit_of_encProd_encIntList x a.entries hx' u (a.pos u)
  have hfl_eq : 2 * k + end1 a.entries u.val - (2 * k + start1 a.entries u.val) + 1 =
      frameLen a.entries[u.val] := by omega
  have hr_st : 2 * (2 * k + start1 a.entries u.val - (2 * k + 1)) + 3 * u.val =
      ratStart a.entries u.val := by
    rw [ratStart_eq_start1]
    omega
  let off := k - ratStart a.entries u.val
  have hoff_lt : off < ratFrameLen a.entries[u.val] := by simp only [ratFrameLen]; omega
  have hslice := encRatList_maxParams_getElem?_slice a.entries u off hoff_lt
  rw [show ratStart a.entries u.val + off = k by omega] at hslice
  rw [encRatList_maxParams_eq_map, hslice, Option.some.injEq,
    boundedBit_delimit_bit x a hx' u off hoff_lt]
  simpa [off, hr_st, hfl_eq, Nat.add_assoc] using hbit

/-- Completeness of `pBoundedBitCell`: any true output bit of `maxParams a` is witnessed by a
matching `(s, p, t)` frame cell. -/
private theorem boundedBit_cell_mpr {N k : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a))
    (hk_some : (encRatList (List.ofFn (maxParams a)))[k]? = some true) :
    ∃ s < N, ∃ p < N, ∃ t < N, pBoundedBitCell x k s p t = true := by
  have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
  have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by have := a.two_le_length; omega)
  have hpos := a.entries_pos
  have hN_eq := length_ofFn_encProd_encUnary encIntList x a.entries hx'
  have hk_lt : k < (encRatList (a.entries.map fun z : ℤ => (z : ℚ))).length := by
    rw [← encRatList_maxParams_eq_map]
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk_some
    exact absurd hk_some (by simp)
  obtain ⟨u, hlo, hhi⟩ := ratStart_find_interval a.entries hent k hk_lt
  have hre : ratEnd a.entries u.val = ratStart a.entries u.val + ratFrameLen a.entries[u.val] := by
    simp [ratEnd, ratStart, Finset.sum_range_succ, List.getD_eq_getElem?_getD, u.isLt]
  let off := k - ratStart a.entries u.val
  have hoff_lt : off < ratFrameLen a.entries[u.val] := by omega
  have hslice := encRatList_maxParams_getElem?_slice a.entries u off hoff_lt
  rw [show ratStart a.entries u.val + off = k by omega] at hslice
  rw [encRatList_maxParams_eq_map, hslice, Option.some.injEq,
    boundedBit_delimit_bit x a hx' u off hoff_lt] at hk_some
  have hfr := (pIsFrame_of_encProd_iff x a.entries hent hpos hx' _ _).mpr ⟨u, rfl, rfl⟩
  have hfr' := hfr
  simp only [pIsFrame, Bool.and_eq_true, decide_eq_true_eq] at hfr'
  rcases hfr'.1.1.1 with ⟨_, hsp, hpN⟩
  have hfl := (frameLen_pos_val _ (hpos _ (List.getElem_mem u.isLt))).1
  have hxb := xBit_of_encProd_encIntList x a.entries hx' u (a.pos u)
  have hfl_eq : 2 * k + end1 a.entries u.val - (2 * k + start1 a.entries u.val) + 1 =
      frameLen a.entries[u.val] := by omega
  have hr_st : 2 * (2 * k + start1 a.entries u.val - (2 * k + 1)) + 3 * u.val =
      ratStart a.entries u.val := by
    rw [ratStart_eq_start1]
    omega
  have hu_ltN : u.val < N := by
    have := length_le_encIntList a.entries hpos
    omega
  have hcnt : pCountEq x (2 * k + start1 a.entries u.val) u.val = true := by
    simp [pCountEq, show 2 * k + start1 a.entries u.val ≤ N by omega, hu_ltN,
      sum_pIsTerm_start1 x a.entries hent hpos hx' u]
  refine ⟨2 * k + start1 a.entries u.val, by omega, 2 * k + end1 a.entries u.val, hpN, u.val,
    hu_ltN, ?_⟩
  simp only [pBoundedBitCell, Bool.and_eq_true, decide_eq_true_eq, hr_st, hfl_eq, hfr, hcnt]
  refine ⟨⟨⟨⟨by simp [start1], hsp, hpN, hu_ltN, hlo, by simp [ratFrameLen] at hoff_lt; omega⟩,
    trivial⟩, trivial⟩, ?_⟩
  simpa [off, hr_st, Nat.add_assoc] using hk_some

private theorem boundedLen_eval (B : ℕ) {N : ℕ} (x : BitString N) :
    evalL (.boundedLen B) 21 N x 0 0 0 0 = true ↔
      ∃ (a : BoundedMaxInstance B) (k : ℕ),
        List.ofFn x = encBitQuery (encBoundedMaxInstance B) (k, a) ∧
          k < (encRatList (List.ofFn (maxParams a.toMaxInstance))).length := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hv, hb⟩, hbl⟩
    obtain ⟨a, k, hx⟩ := pValidCore_mp x hv
    have hba := (pAnyBadB_of_encProd_iff B x a hx).mp hb
    have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
    have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by have := a.two_le_length; omega)
    have hpos := a.entries_pos
    have hlen_pos := encIntList_length_pos a.entries hent hpos
    obtain ⟨_, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries) hlen_pos hx'
    have hsum := (sum_pIsTerm_eq x a.entries hent hpos hx').1
    have hN_eq := length_ofFn_encProd_encUnary encIntList x a.entries hx'
    simp only [decide_eq_true_eq, pBoundedLenQ, Bool.and_eq_true] at hbl
    rcases hbl with ⟨j, _, ⟨_, hff⟩, hlt⟩
    have hjk : j = k := by
      have := (hff_eq (2 * j)).mp hff
      omega
    subst j
    rw [hsum] at hlt
    have hlen_rat : (encRatList (List.ofFn (maxParams a))).length =
        2 * (encIntList a.entries).length + 3 * a.entries.length :=
      encRatList_maxParams_length a
    refine ⟨⟨a, hba⟩, k, hx, ?_⟩
    rw [show ({ toMaxInstance := a, le_bound := hba } : BoundedMaxInstance B).toMaxInstance = a
      from rfl, hlen_rat]
    omega
  · rintro ⟨a, k, hx, hk⟩
    have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
    have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by have := a.two_le_length; omega)
    have hpos := a.entries_pos
    have hlen_pos := encIntList_length_pos a.entries hent hpos
    obtain ⟨h2k, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries) hlen_pos hx'
    have hsum := (sum_pIsTerm_eq x a.entries hent hpos hx').1
    have hN_eq := length_ofFn_encProd_encUnary encIntList x a.entries hx'
    rw [encRatList_maxParams_length] at hk
    refine ⟨⟨pValidCore_mpr x a.toMaxInstance k hx,
      (pAnyBadB_of_encProd_iff B x a.toMaxInstance hx).mpr a.le_bound⟩, ?_⟩
    simp only [decide_eq_true_eq, pBoundedLenQ, Bool.and_eq_true]
    exact ⟨k, by omega, ⟨h2k, (hff_eq (2 * k)).mpr rfl⟩, by omega⟩

private theorem boundedBit_eval (B : ℕ) {N : ℕ} (x : BitString N) :
    evalL (.boundedBit B) 21 N x 0 0 0 0 = true ↔
      ∃ (a : BoundedMaxInstance B) (k : ℕ),
        List.ofFn x = encBitQuery (encBoundedMaxInstance B) (k, a) ∧
          (encRatList (List.ofFn (maxParams a.toMaxInstance)))[k]? = some true := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hv, hb⟩, hbit⟩
    obtain ⟨a, k, hx⟩ := pValidCore_mp x hv
    have hba := (pAnyBadB_of_encProd_iff B x a hx).mp hb
    have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
    have hlen_pos := encIntList_length_pos a.entries
      (List.ne_nil_of_length_pos (by have := a.two_le_length; omega)) a.entries_pos
    obtain ⟨_, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries) hlen_pos hx'
    simp only [decide_eq_true_eq] at hbit
    rcases hbit with ⟨j, _, _, hff, s, hs, p, hp, t, ht, hcell⟩
    have hjk : j = k := by
      have := (hff_eq (2 * j)).mp hff
      omega
    subst j
    exact ⟨⟨a, hba⟩, k, hx, boundedBit_cell_mp x a hx ⟨s, hs, p, hp, t, ht, hcell⟩⟩
  · rintro ⟨a, k, hx, hbit⟩
    have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
    have hlen_pos := encIntList_length_pos a.entries
      (List.ne_nil_of_length_pos (by have := a.two_le_length; omega)) a.toMaxInstance.entries_pos
    obtain ⟨h2k, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries) hlen_pos hx'
    obtain ⟨s, hs, p, hp, t, ht, hcell⟩ := boundedBit_cell_mpr x a.toMaxInstance hx hbit
    refine ⟨⟨pValidCore_mpr x a.toMaxInstance k hx,
      (pAnyBadB_of_encProd_iff B x a.toMaxInstance hx).mpr a.le_bound⟩, ?_⟩
    simp only [decide_eq_true_eq]
    exact ⟨k, by omega, h2k, (hff_eq (2 * k)).mpr rfl, s, hs, p, hp, t, ht, hcell⟩

private theorem encRat_inv_eq (m : ℕ) (hm : 0 < m) :
    encRat ((m : ℚ)⁻¹) = [true, false, true, true, false] ++ m.bits := by
  obtain ⟨hnum, hden⟩ := rat_inv_natCast_num_den hm
  simp only [encRat_apply, encRatData, encProd_apply, encIntBin_apply, hnum, hden, encNat_apply,
    show decide ((1 : ℤ) < 0) = false from rfl, show (1 : ℤ).natAbs = 1 from rfl,
    show (1 : ℕ).bits = [true] from rfl, delimit_eq, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append]

private theorem encRat_inv_length (m : ℕ) (hm : 0 < m) :
    (encRat ((m : ℚ)⁻¹)).length = 5 + m.size := by
  rw [encRat_inv_eq m hm, List.length_append, ← Nat.size_eq_bits_len]; simp

private theorem encRatList_inv_length (m : ℕ) (hm : 0 < m) :
    (encRatList (List.ofFn fun _ : Fin m => ((m : ℚ))⁻¹)).length = m * (2 * m.size + 11) := by
  have hlen := length_encList_of_forall encRat (List.ofFn fun _ : Fin m => ((m : ℚ))⁻¹)
    (k := 5 + m.size) fun q hq => by
      simp only [List.mem_ofFn] at hq; obtain ⟨_, rfl⟩ := hq; exact encRat_inv_length m hm
  simpa [encRatList, show 2 * (5 + m.size) + 1 = 2 * m.size + 11 by omega] using hlen

private theorem delimit_encRat_inv_getElem (m : ℕ) (hm : 0 < m) (r : ℕ)
    (hr : r < 2 * m.size + 11) :
    (delimit (encRat ((m : ℚ)⁻¹)))[r]'(by rw [length_delimit, encRat_inv_length m hm]; omega) =
      initBitAt m r := by
  have hd := congrArg (fun l : List Bool => l[r]?)
    (delimit_eq_ofFn_bits (w := encRat ((m : ℚ)⁻¹)))
  rw [List.getElem?_eq_getElem (by rw [length_delimit, encRat_inv_length m hm]; omega),
    List.getElem?_eq_getElem (by
      simp only [List.length_ofFn, encRat_inv_length m hm]
      omega),
    Option.some.injEq] at hd
  have hlen_inv : ([true, false, true, true, false] ++ m.bits).length = 5 + m.size := by
    rw [← encRat_inv_eq m hm]
    exact encRat_inv_length m hm
  rw [hd]
  simp only [List.getElem_ofFn, Fin.val_cast, encRat_inv_eq m hm, hlen_inv, initBitAt,
    Nat.mod_eq_of_lt hr, decide_eq_true_eq, show 2 * (5 + m.size) = 2 * m.size + 10 by omega]
  by_cases h1 : r = 2 * m.size + 10
  · simp only [h1, ↓reduceIte]
  by_cases h2 : r % 2 = 0
  · simp only [h1, h2, ↓reduceIte]
  simp only [h1, h2, ↓reduceIte]
  rcases hu : r / 2 with _ | _ | _ | _ | _ | u
  · rw [hu]
    rfl
  · rw [hu]
    rfl
  · rw [hu]
    rfl
  · rw [hu]
    rfl
  · rw [hu]
    rfl
  · have h5 : r / 2 = 5 + u := by omega
    have hu5 : 5 + u ≠ 0 ∧ 5 + u ≠ 1 ∧ 5 + u ≠ 2 ∧ 5 + u ≠ 3 ∧ 5 + u ≠ 4 := by omega
    rw [h5, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
      show ([true, false, true, true, false] : List Bool).length = 5 from rfl,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD, bits_getD_eq_testBit]
    simp [hu5.1, hu5.2.1, hu5.2.2.1, hu5.2.2.2.1, hu5.2.2.2.2]

private theorem encRatList_inv_getElem?_iff (m : ℕ) (hm : 0 < m) (k : ℕ) :
    (encRatList (List.ofFn fun _ : Fin m => ((m : ℚ))⁻¹))[k]? = some true ↔
      k < m * (2 * m.size + 11) ∧ initBitAt m k = true := by
  have hget := getElem?_encList_of_forall encRat (List.ofFn fun _ : Fin m => ((m : ℚ))⁻¹)
    (k := 5 + m.size) (fun q hq => by
      simp only [List.mem_ofFn] at hq; obtain ⟨_, rfl⟩ := hq; exact encRat_inv_length m hm) k
  simp only [show 2 * (5 + m.size) + 1 = 2 * m.size + 11 by omega] at hget
  rw [hget]
  by_cases hlt : k / (2 * m.size + 11) < m
  · have hk_lt : k < m * (2 * m.size + 11) := (Nat.div_lt_iff_lt_mul (by omega)).mp hlt
    rw [List.getElem?_ofFn, dite_eq_left (by simpa using hlt), Option.bind_some,
      List.getElem?_eq_getElem (by rw [length_delimit, encRat_inv_length m hm]; exact
        (Nat.mod_lt k (by omega)).trans_eq (by omega)), Option.some.injEq]
    rw [delimit_encRat_inv_getElem m hm (k % (2 * m.size + 11)) (Nat.mod_lt k (by omega))]
    simp [initBitAt, hk_lt]
  · have hk_ge : ¬ k < m * (2 * m.size + 11) :=
      fun h => hlt ((Nat.div_lt_iff_lt_mul (by omega)).mpr h)
    simp [hlt, hk_ge]

private theorem initCell_eval_aux (lenBit : Bool) {N : ℕ} (x : BitString N) (a : MaxInstance)
    (k : ℕ) (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a)) :
    decide (∃ j < N, 2 * j + 1 < N ∧
      decide (∃ m < N, pInitCell x j m (if lenBit then 1 else 0) = true) = true) = true ↔
        if lenBit then
          (encRatList (List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹))[k]? =
            some true
        else k < (encRatList (List.ofFn fun _ : Fin a.entries.length =>
          ((a.entries.length : ℚ))⁻¹)).length := by
  have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
  have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by have := a.two_le_length; omega)
  have hpos := a.entries_pos
  have hm_pos : 0 < a.entries.length := by have := a.two_le_length; omega
  have hlen_pos := encIntList_length_pos a.entries hent hpos
  have hm_ltN : a.entries.length < N := by
    have hN := length_ofFn_encProd_encUnary encIntList x a.entries hx'
    have := length_le_encIntList a.entries hpos
    omega
  have hsum := (sum_pIsTerm_eq x a.entries hent hpos hx').1
  obtain ⟨h2k, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries) hlen_pos hx'
  rw [encRatList_inv_getElem?_iff a.entries.length hm_pos,
    encRatList_inv_length a.entries.length hm_pos]
  simp only [pInitCell, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, _, _, m, hmN, ⟨⟨⟨⟨h2j, _, hm2, _, hj_lt⟩, hff⟩, hcnt⟩, hbit⟩⟩
    have hjk : j = k := by
      have := (hff_eq (2 * j)).mp hff
      omega
    subst j
    simp only [pCountEq, Bool.and_eq_true, decide_eq_true_eq] at hcnt
    have hma : m = a.entries.length := by
      rw [hsum] at hcnt
      exact hcnt.2
    subst m
    cases lenBit
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbit ⊢
      exact hj_lt
    · simp only [↓reduceIte, one_ne_zero] at hbit ⊢
      exact ⟨hj_lt, hbit⟩
  · intro hk
    refine ⟨k, by omega, h2k, a.entries.length, hm_ltN, ?_⟩
    cases lenBit
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk ⊢
      refine ⟨⟨⟨⟨h2k, hm_ltN, a.two_le_length, by omega, hk⟩, (hff_eq (2 * k)).mpr rfl⟩, ?_⟩,
        trivial⟩
      simp [pCountEq, hm_ltN, hsum]
    · simp only [↓reduceIte, one_ne_zero] at hk ⊢
      refine ⟨⟨⟨⟨h2k, hm_ltN, a.two_le_length, by omega, hk.1⟩,
          (hff_eq (2 * k)).mpr rfl⟩, ?_⟩, hk.2⟩
      simp [pCountEq, hm_ltN, hsum]

private theorem initLen_eval {N : ℕ} (x : BitString N) :
    evalL .initLen 21 N x 0 0 0 0 = true ↔
      ∃ (a : MaxInstance) (k : ℕ), List.ofFn x = encBitQuery encMaxInstance (k, a) ∧
        k < (encRatList (List.ofFn fun _ : Fin a.entries.length =>
          ((a.entries.length : ℚ))⁻¹)).length := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte, Bool.and_eq_true]
  constructor
  · rintro ⟨hv, hi⟩
    obtain ⟨a, k, hx⟩ := pValidCore_mp x hv
    exact ⟨a, k, hx, by simpa using (initCell_eval_aux false x a k hx).mp hi⟩
  · rintro ⟨a, k, hx, hk⟩
    exact ⟨pValidCore_mpr x a k hx,
      by simpa using (initCell_eval_aux false x a k hx).mpr hk⟩

private theorem initBit_eval {N : ℕ} (x : BitString N) :
    evalL .initBit 21 N x 0 0 0 0 = true ↔
      ∃ (a : MaxInstance) (k : ℕ), List.ofFn x = encBitQuery encMaxInstance (k, a) ∧
        (encRatList (List.ofFn fun _ : Fin a.entries.length =>
          ((a.entries.length : ℚ))⁻¹))[k]? = some true := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte, Bool.and_eq_true]
  constructor
  · rintro ⟨hv, hi⟩
    obtain ⟨a, k, hx⟩ := pValidCore_mp x hv
    exact ⟨a, k, hx, by simpa using (initCell_eval_aux true x a k hx).mp hi⟩
  · rintro ⟨a, k, hx, hk⟩
    exact ⟨pValidCore_mpr x a k hx,
      by simpa using (initCell_eval_aux true x a k hx).mpr hk⟩

private theorem initLenB_eval (B : ℕ) {N : ℕ} (x : BitString N) :
    evalL (.initLenB B) 21 N x 0 0 0 0 = true ↔
      ∃ (a : BoundedMaxInstance B) (k : ℕ),
        List.ofFn x = encBitQuery (encBoundedMaxInstance B) (k, a) ∧
          k < (encRatList (List.ofFn fun _ : Fin a.entries.length =>
            ((a.entries.length : ℚ))⁻¹)).length := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hv, hb⟩, hi⟩
    obtain ⟨a, k, hx⟩ := pValidCore_mp x hv
    exact ⟨⟨a, (pAnyBadB_of_encProd_iff B x a hx).mp hb⟩, k, hx,
      by simpa using (initCell_eval_aux false x a k hx).mp hi⟩
  · rintro ⟨a, k, hx, hk⟩
    have hx' : List.ofFn x = encProd encUnary encMaxInstance (k, a.toMaxInstance) := hx
    exact ⟨⟨pValidCore_mpr x a.toMaxInstance k hx',
      (pAnyBadB_of_encProd_iff B x a.toMaxInstance hx').mpr a.le_bound⟩,
      by simpa using (initCell_eval_aux false x a.toMaxInstance k hx').mpr hk⟩

private theorem initBitB_eval (B : ℕ) {N : ℕ} (x : BitString N) :
    evalL (.initBitB B) 21 N x 0 0 0 0 = true ↔
      ∃ (a : BoundedMaxInstance B) (k : ℕ),
        List.ofFn x = encBitQuery (encBoundedMaxInstance B) (k, a) ∧
          (encRatList (List.ofFn fun _ : Fin a.entries.length =>
            ((a.entries.length : ℚ))⁻¹))[k]? = some true := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hv, hb⟩, hi⟩
    obtain ⟨a, k, hx⟩ := pValidCore_mp x hv
    exact ⟨⟨a, (pAnyBadB_of_encProd_iff B x a hx).mp hb⟩, k, hx,
      by simpa using (initCell_eval_aux true x a k hx).mp hi⟩
  · rintro ⟨a, k, hx, hk⟩
    have hx' : List.ofFn x = encProd encUnary encMaxInstance (k, a.toMaxInstance) := hx
    exact ⟨⟨pValidCore_mpr x a.toMaxInstance k hx',
      (pAnyBadB_of_encProd_iff B x a.toMaxInstance hx').mpr a.le_bound⟩,
      by simpa using (initCell_eval_aux true x a.toMaxInstance k hx').mpr hk⟩

/-! ### Part 6: Uniformity theorems (`NC¹` shape/params and `NC` initialization) -/

private theorem mem_TC0_of_maxTC (q : MaxTCQuery) (L : Language Bool)
    (hout : ∀ (N : ℕ) (x : BitString N), evalL q 21 N x 0 0 0 0 = true ↔ List.ofFn x ∈ L) :
    L ∈ LogspaceUniformTC 0 :=
  (maxTC q).mem_logspaceUniformTC_zero L (maxVal q) (fun _ x i => by simp [maxVal, i.isLt])
    (maxTC_hval_gate q) fun N x => by
      dsimp [maxTC]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      exact hout N x

/-- Uniform `NC¹` extraction of the input dimension `a.entries.length` for arbitrary-bit-width
`MaxInstance`. -/
theorem maxShape_uniform :
    BitComputableIn nc1Discipline.paramClass encMaxInstance encUnary
      (fun a => a.entries.length) := by
  refine ⟨⟨fun L => L, by fun_prop, fun a => ?_⟩, ?_, ?_⟩
  · simp only [encUnary_apply, List.length_replicate, encMaxInstance]
    exact length_le_encIntList a.entries a.entries_pos
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC .shape _ fun N x => ?_)
    rw [shape_eval]
    simp only [outputBitLanguage, encUnary_apply]
    refine exists_congr fun a => exists_congr fun k => and_congr_right fun _ =>
      ⟨fun hk => by simp [hk], fun hk => ?_⟩
    by_cases hlt : k < a.entries.length
    · exact hlt
    · simp [hlt] at hk
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC .shape _ fun N x => ?_)
    rw [shape_eval]
    simp only [outputLenLanguage, encUnary_apply, List.length_replicate]
    rfl

/-- Uniform `NC¹` extraction of the input dimension `a.entries.length` for bounded-entry
`BoundedMaxInstance B`. -/
theorem boundedMaxShape_uniform (B : ℕ) :
    BitComputableIn nc1Discipline.paramClass (encBoundedMaxInstance B) encUnary
      (fun a => a.entries.length) := by
  refine ⟨⟨fun L => L, by fun_prop, fun a => ?_⟩, ?_, ?_⟩
  · simp only [encUnary_apply, List.length_replicate, encBoundedMaxInstance]
    exact length_le_encIntList a.entries a.toMaxInstance.entries_pos
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC (.shapeB B) _ fun N x => ?_)
    rw [shapeB_eval B]
    simp only [outputBitLanguage, encUnary_apply]
    refine exists_congr fun a => exists_congr fun k => and_congr_right fun _ =>
      ⟨fun hk => by simp [hk], fun hk => ?_⟩
    by_cases hlt : k < a.entries.length
    · exact hlt
    · simp [hlt] at hk
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC (.shapeB B) _ fun N x => ?_)
    rw [shapeB_eval B]
    simp only [outputLenLanguage, encUnary_apply, List.length_replicate]
    rfl

/-- Uniform `NC¹` extraction of the rescaled `[2, 3]` rational parameters `rescaledMaxParams a`
for arbitrary-bit-width `MaxInstance`. -/
theorem maxRescaledParams_uniform :
    BitComputableIn nc1Discipline.paramClass encMaxInstance encRatList
      (fun a => List.ofFn (rescaledMaxParams a)) := by
  refine ⟨⟨fun L => 17 * L, by fun_prop, fun a => ?_⟩, ?_, ?_⟩
  · rw [encRatList_rescaled_length]
    exact Nat.mul_le_mul_left 17 (length_le_encIntList a.entries a.entries_pos)
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC .rescaledBit _ fun N x => ?_)
    rw [rescaledBit_eval]
    simp only [outputBitLanguage]
    rfl
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC .rescaledLen _ fun N x => ?_)
    rw [rescaledLen_eval]
    simp only [outputLenLanguage]
    rfl

/-- Uniform `NC¹` extraction of the rational parameters `maxParams a.toMaxInstance` for
bounded-entry `BoundedMaxInstance B`. -/
theorem boundedMaxParams_uniform (B : ℕ) :
    BitComputableIn nc1Discipline.paramClass (encBoundedMaxInstance B) encRatList
      (fun a => List.ofFn (maxParams a.toMaxInstance)) := by
  refine ⟨⟨fun L => 5 * L, by fun_prop, fun a => ?_⟩, ?_, ?_⟩
  · rw [encRatList_maxParams_length]
    have hl := length_le_encIntList a.entries a.toMaxInstance.entries_pos
    change 2 * (encIntList a.entries).length + 3 * a.entries.length ≤
      5 * (encIntList a.entries).length
    omega
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC (.boundedBit B) _ fun N x => ?_)
    rw [boundedBit_eval]
    simp only [outputBitLanguage]
    rfl
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC (.boundedLen B) _ fun N x => ?_)
    rw [boundedLen_eval]
    simp only [outputLenLanguage]
    rfl

/-- Uniform `NC` (`LogspaceUniformNCAll`) initialization of the simplex barycenter `(1/m, ..., 1/m)`
for arbitrary-bit-width `MaxInstance`. -/
theorem maxInit_uniform :
    BitComputableIn nc1Discipline.initClass encMaxInstance encRatList
      (fun a => List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹) := by
  refine ⟨⟨fun L => 2 * L ^ 2 + 11 * L, by fun_prop, fun a => ?_⟩, ?_, ?_⟩
  · have hm : 0 < a.entries.length := by have := a.two_le_length; omega
    have hl := length_le_encIntList a.entries a.entries_pos
    rw [encRatList_inv_length a.entries.length hm]
    calc a.entries.length * (2 * a.entries.length.size + 11)
        ≤ a.entries.length * (2 * a.entries.length + 11) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2
            (Nat.size_le.mpr Nat.lt_two_pow_self)) 11)
      _ ≤ (encIntList a.entries).length * (2 * (encIntList a.entries).length + 11) :=
          Nat.mul_le_mul hl (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hl) 11)
      _ = 2 * (encMaxInstance a).length ^ 2 + 11 * (encMaxInstance a).length := by
          change _ = 2 * (encIntList a.entries).length ^ 2 + 11 * (encIntList a.entries).length
          ring
  · refine mem_LogspaceUniformNCAll.mpr ⟨1, LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC .initBit _ fun N x => ?_)⟩
    rw [initBit_eval]
    simp only [outputBitLanguage]
    rfl
  · refine mem_LogspaceUniformNCAll.mpr ⟨1, LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC .initLen _ fun N x => ?_)⟩
    rw [initLen_eval]
    simp only [outputLenLanguage]
    rfl

/-- Uniform `NC` (`LogspaceUniformNCAll`) initialization of the simplex barycenter `(1/m, ..., 1/m)`
for bounded-entry `BoundedMaxInstance B`. -/
theorem boundedMaxInit_uniform (B : ℕ) :
    BitComputableIn nc1Discipline.initClass (encBoundedMaxInstance B) encRatList
      (fun a => List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹) := by
  refine ⟨⟨fun L => 2 * L ^ 2 + 11 * L, by fun_prop, fun a => ?_⟩, ?_, ?_⟩
  · have hm : 0 < a.entries.length := by have := a.two_le_length; omega
    have hl := length_le_encIntList a.entries a.toMaxInstance.entries_pos
    rw [encRatList_inv_length a.entries.length hm]
    calc a.entries.length * (2 * a.entries.length.size + 11)
        ≤ a.entries.length * (2 * a.entries.length + 11) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2
            (Nat.size_le.mpr Nat.lt_two_pow_self)) 11)
      _ ≤ (encIntList a.entries).length * (2 * (encIntList a.entries).length + 11) :=
          Nat.mul_le_mul hl (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hl) 11)
      _ = 2 * (encBoundedMaxInstance B a).length ^ 2 + 11 * (encBoundedMaxInstance B a).length := by
          change _ = 2 * (encIntList a.entries).length ^ 2 + 11 * (encIntList a.entries).length
          ring
  · refine mem_LogspaceUniformNCAll.mpr ⟨1, LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC (.initBitB B) _ fun N x => ?_)⟩
    rw [initBitB_eval B]
    simp only [outputBitLanguage]
    rfl
  · refine mem_LogspaceUniformNCAll.mpr ⟨1, LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC (.initLenB B) _ fun N x => ?_)⟩
    rw [initLenB_eval B]
    simp only [outputLenLanguage]
    rfl

end Cslib.Complexity.ContinuousTime
