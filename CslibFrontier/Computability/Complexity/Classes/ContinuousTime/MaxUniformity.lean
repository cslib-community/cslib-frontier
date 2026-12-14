/-
Copyright (c) 2026 Christian Reitwiessner et al. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.VectorField
import CslibFrontier.Computability.Circuit.Boolean.UniformAC0DNF
import CslibFrontier.Computability.Circuit.Boolean.UniformTC
import CslibFrontier.Computability.Circuit.CastLE
import CslibFrontier.Computability.Circuit.Encoding.LogSpace
import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Circuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LogSpace
import CslibFrontier.Tactic.Space

/-!
# Uniform Boolean circuit constructions for the `MAX` continuous-time flow

Discharges all five `nc1Discipline` circuit-compilation obligations for both bounded-entry `MAX`
(`BoundedMaxInstance B`, feeding raw `a.entries` directly into the replicator ODE) and
arbitrary-bit-width `MAX` (`MaxInstance`, precomputing the unique-maximum indicator in
`nc1Discipline.paramClass = LogspaceUniformNC 1` into `{2, 3}`):

* `maxField_uniform`: `LogspaceUniformAC 0 ⊆ LogspaceUniformNC 1` generation of `maxVectorField`
  via `mem_LogspaceUniformAC_zero_unaryQuery` and logspace unary-pair tokenization.
* `maxDecode_uniform`: `LogspaceUniformAC 0 ⊆ LogspaceUniformNC 1` decoding of `List.findIdx id`
  via `mem_LogspaceUniformAC_zero_of_dnf_range`.
* `maxShape_uniform`, `boundedMaxShape_uniform`, `maxIndicatorParams_uniform`,
  `boundedMaxParams_uniform`: `LogspaceUniformTC 0 ⊆ LogspaceUniformNC 1` uniform extraction of
  shape and parameters from `encIntList`, compiled via a shared layered `TC⁰` builder
  (`LayeredTCSpec`) and `Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots`.
* `maxInit_uniform`, `boundedMaxInit_uniform`: `LogspaceUniformNCAll` initialization of the simplex
  barycenter `(1/m, ..., 1/m)` via `L ⊆ NL ⊆ LogspaceUniformNC 2 ⊆ LogspaceUniformNCAll`
  (`NL_subset_logspaceUniformNC_two`) and logspace transducers.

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
For any fixed `B ≥ 2`, this retains arbitrary list lengths `m ≥ 2` and all unit-gap
`[1, ..., 1, 2]` instances exhibiting `Θ(log m)` halting time while satisfying
`ContinuousTimeSystem`'s uniform parameter, speed, and spectral bounds. -/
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

/-- Unique-maximum indicator parameters into `{2, 3}` for arbitrary-bit-width `MAX`: `3` at
`a.maxIdx` and `2` at all other coordinates. Unlike `boundedMaxIndex_mem_FCLOG`, which feeds raw
`a.entries` directly into the replicator ODE, `maxIndex_mem_FCLOG` precomputes this indicator in
`nc1Discipline.paramClass = LogspaceUniformNC 1` (`maxIndicatorParams_uniform`) so parameter,
speed, and spectral bounds stay `≤ 3` with unit gap `3 - 2 = 1` regardless of integer bit
width. -/
@[expose] def maxIndicatorParams (a : MaxInstance) : Fin a.entries.length → ℚ :=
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

private theorem bitComputableIn_AC0_of_logSpace_unary {β : Type} {encOut : β ↪ List Bool}
    (f : ℕ → β) (hf : ComputableInLogSpace f encUnary encOut) :
    BitComputableIn (LogspaceUniformAC 0) encUnary encOut f := by
  obtain ⟨c, d, hlen⟩ := hf.polyBounded_length.exists_le
  refine ⟨⟨fun n => c * (n + 1) ^ d, PolynomiallyBounded.of_forall_le c d fun _ => le_rfl,
      fun m => ?_⟩, ?_, ?_⟩
  · simpa only [encUnary_apply, List.length_replicate] using hlen m
  · let P (j m : ℕ) : Bool := ((encOut (f m)).drop j).headD false
    have hOut : ComputableInLogSpace (fun m => encOut (f m)) encUnary encBits :=
      hf.encoding_comp
    have hP : ComputableInLogSpace (fun p : ℕ × ℕ => P p.1 p.2)
        (encProd encUnary encUnary) encBool := by
      have harg : ComputableInLogSpace (fun p : ℕ × ℕ => encOut (f p.2))
          (encProd encUnary encUnary) encBits := hOut.comp' (by logspace)
      dsimp only [P]
      logspace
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
        | some b => cases b <;> simp [hget] at hj ⊢
    rw [hlang]
    exact mem_LogspaceUniformAC_zero_unaryQuery P hP
  · let Q (j m : ℕ) : Bool := decide (j < (encOut (f m)).length)
    have hOut : ComputableInLogSpace (fun m => encOut (f m)) encUnary encBits :=
      hf.encoding_comp
    have hQ : ComputableInLogSpace (fun p : ℕ × ℕ => Q p.1 p.2)
        (encProd encUnary encUnary) encBool := by
      have harg : ComputableInLogSpace (fun p : ℕ × ℕ => encOut (f p.2))
          (encProd encUnary encUnary) encBits := hOut.comp' (by logspace)
      dsimp only [Q]
      logspace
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

private theorem computableInLogSpace_exprToken_tag (tag : List Bool) (f : ℕ → ExprToken)
    (hf : ∀ n, encExprToken (f n) = tag ++ encNat n) :
    ComputableInLogSpace f encUnary encExprToken :=
  ((ComputableInLogSpace.const (encIn := encUnary) (encMid := encBits) tag).bitsAppend
    (ComputableInLogSpace.unaryToBinary
      (ComputableInLogSpace.id (encIn := encUnary))).encoding_comp).congr
    fun n => hf n

private theorem computableInLogSpace_maxFieldExprTokens :
    ComputableInLogSpace
      (fun p : ℕ × ℕ =>
        maxFieldTokPrefix p.1 p.2 ++ ((List.range p.1).map maxFieldTokPair).flatten)
      (encProd encUnary encUnary) (encList encExprToken) := by
  have hvar := computableInLogSpace_exprToken_tag [false, false, false] ExprToken.var fun _ => rfl
  have hpar := computableInLogSpace_exprToken_tag [false, false, true] ExprToken.param fun _ => rfl
  have hsum := computableInLogSpace_exprToken_tag [true, true, false] ExprToken.sum fun _ => rfl
  have hs := ComputableInLogSpace.snd (encProd encUnary encUnary) encUnary
  have hpref : ComputableInLogSpace (fun p : ℕ × ℕ => maxFieldTokPrefix p.1 p.2)
      (encProd encUnary encUnary) (encList encExprToken) :=
    ComputableInLogSpace.listCons (ComputableInLogSpace.const ExprToken.mul)
      (ComputableInLogSpace.listCons (hvar.comp' (ComputableInLogSpace.snd encUnary encUnary))
        (ComputableInLogSpace.listCons (ComputableInLogSpace.const ExprToken.add)
          (ComputableInLogSpace.listCons (hpar.comp' (ComputableInLogSpace.snd encUnary encUnary))
            (ComputableInLogSpace.listCons (ComputableInLogSpace.const ExprToken.neg)
              (ComputableInLogSpace.listCons
                (hsum.comp' (ComputableInLogSpace.fst encUnary encUnary))
                (ComputableInLogSpace.const []))))))
  have hpair : ComputableInLogSpace (fun q : (ℕ × ℕ) × ℕ => maxFieldTokPair q.2)
      (encProd (encProd encUnary encUnary) encUnary) (encList encExprToken) :=
    ComputableInLogSpace.listCons (ComputableInLogSpace.const ExprToken.mul)
      (ComputableInLogSpace.listCons (hpar.comp' hs)
        (ComputableInLogSpace.listCons (hvar.comp' hs) (ComputableInLogSpace.const [])))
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

private theorem getElem?_bits_eq_some_true_iff (n j : ℕ) :
    n.bits[j]? = some true ↔ n.testBit j = true := by
  rw [← BinarySub.bits_getD, List.getD_eq_getElem?_getD]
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
  have hop : ComputableInLogSpace (fun p : ℕ × ℕ => Unbounded.Op.and (decodeClauseLen p.1 p.2))
      (encProd encUnary encUnary) Unbounded.encOp :=
    (show ComputableInLogSpace (fun p : ℕ × ℕ => 2 * decodeClauseLen p.1 p.2 + 1)
        (encProd encUnary encUnary) encUnary by
      have h := computableInLogSpace_decodeClauseLen
      logspace).congr fun _ => rfl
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
    refine (ofFn_eq_encProd_encUnary_encBits_iff x j bs).mpr ⟨hjN, fun r hr => ?_, ?_, rfl⟩
    · have h0 := hall ⟨r.val, lt_min (by omega) r.isLt⟩
      rw [ite_eq_left hr] at h0
      exact h0
    · have h0 := hall ⟨2 * j, lt_min (by omega) hjN⟩
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl] at h0
      exact h0
  have hfind : bs.findIdx id = k := by
    have hlen_bs : bs.length = N - (2 * j + 1) := by simp [bs]
    refine (findIdx_id_eq_iff bs k).mpr ⟨by omega, fun t htl ht => ?_, fun hkt => ?_⟩
    · have h0 := hall ⟨2 * j + 1 + t, by omega⟩
      dsimp only at h0
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at h0
      simpa [bs, List.getElem_drop, List.getElem_ofFn] using h0
    · have h0 := hall ⟨2 * j + 1 + k, by omega⟩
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
  obtain ⟨hjN, hones, hzero, hdrop⟩ := (ofFn_eq_encProd_encUnary_encBits_iff x j bs).mp hxeq
  let k := bs.findIdx id
  have hN : bs.length = N - (2 * j + 1) := by simpa using congrArg List.length hdrop
  have hk_le : k ≤ N - (2 * j + 1) := hN ▸ findIdx_le_length bs
  have hfind := (findIdx_id_eq_iff bs k).mp rfl
  let idx := j * (N + 1) + k
  have hidx_eq : idx = k + (N + 1) * j := by dsimp only [idx]; ring
  have hj_eq : idx / (N + 1) = j := by
    rw [hidx_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hk_eq : idx % (N + 1) = k := by
    rw [hidx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hidx_lt : idx < N * (N + 1) := by
    have hmul : (j + 1) * (N + 1) ≤ N * (N + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hmul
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
      · simpa [hr1, hr2, hr3, hget] using hfind.2.1 _ (by omega) (by omega)
      · have hklt : k < bs.length := by omega
        simpa [hr1, hr2, hr3, hget, show r.val - (2 * j + 1) = k by omega] using hfind.2.2 hklt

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

private theorem computableInLogSpace_unaryTestBit :
    ComputableInLogSpace (fun p : ℕ × ℕ => p.2.testBit p.1)
      (encProd encUnary encUnary) encBool := by
  have hbin : ComputableInLogSpace (fun p : ℕ × ℕ => (p.2).bits)
      (encProd encUnary encUnary) encBits :=
    (ComputableInLogSpace.unaryToBinary (by logspace :
      ComputableInLogSpace (fun p : ℕ × ℕ => p.2)
        (encProd encUnary encUnary) encUnary)).encoding_comp
  exact (show ComputableInLogSpace (fun p : ℕ × ℕ => ((p.2).bits.drop p.1).headD false)
      (encProd encUnary encUnary) encBool by logspace).congr_fun fun p => by
    simp only [List.headD_eq_head?, List.head?_drop, ← List.getD_eq_getElem?_getD,
      BinarySub.bits_getD]

/-- Uniform `NC¹` decoding of `bs.findIdx id` (`LogspaceUniformAC 0 ⊆ LogspaceUniformNC 1`). -/
theorem maxDecode_uniform :
    BitComputableIn nc1Discipline.paramClass encBits encNat (fun bs => bs.findIdx id) := by
  refine BitComputableIn.of_ac0_to_nc1 ⟨⟨fun L => L + 1, by fun_prop, fun bs => ?_⟩, ?_, ?_⟩
  · simp only [encNat_apply, Nat.size_eq_bits_len, encBits_apply]
    have h1 : (bs.findIdx id).size ≤ bs.findIdx id + 1 :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_succ _)
    exact h1.trans (Nat.add_le_add_right (findIdx_le_length bs) 1)
  · have hlang : outputBitLanguage encBits encNat (fun bs => bs.findIdx id) =
        {w | ∃ (bs : List Bool) (j : ℕ),
          w = encProd encUnary encBits (j, bs) ∧ (bs.findIdx id).testBit j = true} := by
      ext w
      simp only [outputBitLanguage, encBitQuery, encNat_apply, getElem?_bits_eq_some_true_iff]
    rw [hlang]
    exact mem_LogspaceUniformAC_zero_findIdx_query (fun j k => k.testBit j)
      computableInLogSpace_unaryTestBit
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
    (l₁.wires j).toNat =
      (l₂.wires (Fin.cast (congrArg (fun l => σ.Arity l.op) h) j)).toNat := by
  subst h
  rfl

private theorem wire_eq_input_of_toNat {n g : ℕ} (w : Wire n g) {i : ℕ} (hi : i < n)
    (hw : w.toNat = i) : w = .input ⟨i, hi⟩ :=
  Wire.toNat_injective (hw.trans (Wire.toNat_input ⟨i, hi⟩).symm)

private theorem wire_eq_gate_of_toNat {n g : ℕ} (w : Wire n g) {k : ℕ} (hk : n ≤ k)
    (hk' : k < n + g) (hw : w.toNat = k) : w = .gate ⟨k - n, by omega⟩ :=
  Wire.toNat_injective (by simp [hw, show n + (k - n) = k by omega])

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
  hopNum : ComputableInSpace (fun p : ℕ × ℕ => (op p.1 p.2).toNat)
    (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length
  harity : ComputableInSpace (fun p : ℕ × ℕ => (op p.1 p.2).arity)
    (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length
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
  exact Wire.toNat_castLE k.isLt.le _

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
    ∀ g (hg : g < (S.toCircuit n).size),
      (S.toCircuit n).program.depths ⟨g, hg⟩ ≤ S.layer n g := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg
    have hg' : g < S.numG n := hg
    have h1 : 1 ≤ S.layer n g := S.layer_pos n g hg'
    rw [Program.depths_eq_depth_lines, ← Line.depthWith_one, Line.depthWith_eq_sup]
    simp only [Pi.one_apply]
    have hsup : Finset.univ.sup (fun a => (S.toCircuit n).program.wireDepths
        (((S.toCircuit n).program.lines ⟨g, hg⟩).wires a)) ≤ S.layer n g - 1 := by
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

private theorem extInterpretation_op_eq (G : ∀ m, BooleanFunction m)
    {op₁ op₂ : Unbounded.ExtOp} (hop : op₁ = op₂) (f : ℕ → Bool) :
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
      let g : Fin (S.toCircuit n).size := ⟨w - n, by omega⟩
      have hg : n + g.val = w := Nat.add_sub_of_le hge
      rw [wire_eq_gate_of_toNat _ hge hw (Wire.toNat_ofNat _ _), Program.trace_gate]
      have h1 : ∀ j, (S.toCircuit n).program.trace (Unbounded.extInterpretation majority) x
          (((S.toCircuit n).program.lines g).wires j) = val (S.wireAt n g.val j.val) :=
        fun j => by
          have hj_ar : j.val < (S.op n g.val).arity :=
            lt_of_lt_of_eq j.isLt (congrArg Unbounded.ExtOp.arity (S.toCircuit_lines_op n g))
          have hltw : S.wireAt n g.val j.val < w :=
            (S.wireAt_lt n ⟨g.val, g.isLt⟩ ⟨j.val, hj_ar⟩).trans_eq hg
          have hw_eq : ((S.toCircuit n).program.lines g).wires j =
              Wire.ofNat (S.wireAt n g.val j.val) (hltw.trans hw) :=
            Wire.toNat_injective
              ((S.toCircuit_lines_wires_toNat n g j).trans (Wire.toNat_ofNat _ _).symm)
          rw [hw_eq]
          exact ih _ hltw (hltw.trans hw)
      have hsz : (S.toCircuit n).size = S.numG n := rfl
      have hstep := hval_gate ⟨w - n, by omega⟩
      rw [show n + (⟨w - n, _⟩ : Fin (S.numG n)).val = w from hg] at hstep
      rw [funext h1]
      exact (extInterpretation_op_eq majority (S.toCircuit_lines_op n g)
        (fun k => val (S.wireAt n g.val k))).trans hstep.symm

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
      | succ i =>
        exact Or.inl ⟨i, ha, hb, fun j hj => hall j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩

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
    (hp5 : 5 ≤ p) (hp_odd : p % 2 = 1)
    (heven : ∀ r, 1 ≤ r → r < p → r % 2 = 1 → uBit u r = true)
    (hw0 : uBit u 2 = false) (hwlast : uBit u (p - 1) = true) :
    ∃ m : ℕ, 0 < m ∧ u.take p = delimit (encIntBin (m : ℤ)) := by
  have hpL := hp.2.1
  let d := (p - 1) / 2
  let front : List Bool := List.ofFn fun i : Fin (d - 2) => u[2 * i.val + 3]'(by omega)
  refine ⟨front.foldr Nat.bit 1, Nat.pos_of_ne_zero (Nat.foldr_bit_one_ne_zero front),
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
  have hp'_le := hp'.2.1
  have hp_pos := hp.1
  have hp_le := hp.2.1
  have hs'_pos : 1 ≤ s' := hs'.elim (fun h => h ▸ le_rfl) fun h => by have := h.1; omega
  have hg := hgood (p + s') (p + p') (by omega)
    (hs'.elim (fun h => Or.inr (by simpa [h] using hp)) fun h =>
      have h1 := h.1
      Or.inr ((hshift (p + s' - 1) (by omega)
        (by rw [List.length_drop] at hp'_le; omega)).mpr
        (by simpa [show p + s' - 1 - p = s' - 1 by omega] using h)))
    ((hshift (p + p') (by have := hp'.1; omega) (by rw [List.length_drop] at hp'_le; omega)).mpr
      (by simpa using hp'))
    fun r hr1 hr2 htr => hmin' (r - p) (by omega) (by omega)
      ((hshift r (by omega) (by rw [List.length_drop] at hp'_le; omega)).mp htr)
  have drop_uBit : ∀ t, 1 ≤ t → uBit (u.drop p) t = uBit u (p + t) := fun t ht => by
    simp only [uBit, show t ≠ 0 by omega, show p + t ≠ 0 by omega, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2; omega
  exact ⟨by omega, (drop_uBit (s' + 1) (by omega)).trans (by simpa [Nat.add_assoc] using hg.2.1),
    (drop_uBit (p' - 1) (by omega)).trans (by simpa [show p + (p' - 1) = p + p' - 1 by omega] using
      hg.2.2)⟩

private theorem parse_encIntList_of_isTerm1 :
    ∀ n (u : List Bool), u.length = n → u ≠ [] → IsTerm1 u u.length →
      (∀ s p, s ≤ p → (s = 1 ∨ IsTerm1 u (s - 1)) → IsTerm1 u p →
        (∀ r, s ≤ r → r < p → ¬ IsTerm1 u r) →
        s + 4 ≤ p ∧ uBit u (s + 1) = false ∧ uBit u (p - 1) = true) →
      ∃ entries : List ℤ,
        entries ≠ [] ∧ (∀ z ∈ entries, 0 < z) ∧ u = encIntList entries := by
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
    obtain ⟨m, hm_pos, htake⟩ :=
      prefix_word_eq_encIntBin u hp hgp.1 hp_odd heven hgp.2.1 hgp.2.2
    by_cases hpend : p = u.length
    · refine ⟨[(m : ℤ)], List.cons_ne_nil _ _, by simp [hm_pos], ?_⟩
      rw [← List.take_of_length_le hpend.ge, htake, encIntList, encList_cons, encList_nil]
      simp
    · have hplt : p < u.length := lt_of_le_of_ne hp.2.1 hpend
      have hdrop_end : IsTerm1 (u.drop p) (u.drop p).length := by
        rw [List.length_drop, ← hshift u.length hplt le_rfl]; exact hend
      obtain ⟨rest, _, hrest_pos, hrest_eq⟩ := ih (u.drop p).length (by simp; omega)
        (u.drop p) rfl (by simp; omega) hdrop_end (drop_good_of_prefix u hp hshift hgood)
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
  have hdw_len : (delimit w).length = 2 * w.length + 1 := length_delimit w
  have hdw_len' : dw.length = 2 * w.length + 1 := hdw_len
  have heven : ∀ r, 1 ≤ r → r < dw.length → r % 2 = 1 → uBit (dw ++ rest) r = true := by
    intro r hr1 hrL hodd
    simp only [uBit, show r ≠ 0 by omega, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
      Option.getD_some]
    have hwlen : 0 < w.length := List.length_pos_of_ne_nil _hw
    simp only [dw, delimit_eq_ofFn_bits, List.getElem_ofFn]
    simp [show r - 1 ≠ 2 * w.length by omega, show (r - 1) % 2 = 0 by omega]
  have hterm_dw : IsTerm1 (dw ++ rest) dw.length := by
    let S : Finset ℕ := (Finset.range dw.length).filter fun q => uBit (dw ++ rest) q = false
    have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩
    let q := S.max' ⟨0, h0⟩
    obtain ⟨hq_lt, hqf⟩ := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)
    rw [Finset.mem_range] at hq_lt
    have hq_even : q % 2 = 0 := by
      by_contra hq1; exact Bool.noConfusion ((heven q (by omega) hq_lt (by omega)).symm.trans hqf)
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
    intro r hr1 hrL ⟨_, _, hrf, q, hqr, hqf, _, hpar⟩
    have hq_even : q % 2 = 0 := by
      by_contra hq1; exact absurd (heven q (by omega) (hqr.trans hrL) (by omega)) (by simp [hqf])
    exact absurd (heven r hr1 hrL (by omega)) (by simp [hrf])
  have hshift := (isTerm1_prefix_frame (dw ++ rest) hterm_dw hno_early).2.2
  intro p
  rcases lt_trichotomy p dw.length with hlt | rfl | hgt
  · exact ⟨fun h => absurd h (hno_early p h.1 hlt), by rintro (h | ⟨h1, _⟩) <;> omega⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ => hterm_dw⟩
  · have hdrop : (dw ++ rest).drop dw.length = rest := List.drop_left' rfl
    refine ⟨fun h => Or.inr ⟨hgt, (hdrop ▸ (hshift p hgt h.2.1).mp h)⟩, ?_⟩
    rintro (h | ⟨_, hr⟩)
    · omega
    · have := hr.2.1
      rw [hshift p hgt (by rw [List.length_append]; omega), hdrop]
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

private abbrev opNot : ℕ := 0
private abbrev opAnd (m : ℕ) : ℕ := 3 * m + 1
private abbrev opOr (m : ℕ) : ℕ := 3 * m + 2
private abbrev opGate (m : ℕ) : ℕ := 3 * m + 3

private def extOpOfCode (c : ℕ) : Unbounded.ExtOp :=
  if c = 0 then .ac .not
  else if c % 3 = 1 then .ac (.and (c / 3))
  else if c % 3 = 2 then .ac (.or (c / 3))
  else .gate (c / 3 - 1)

private def extArityOfCode (c : ℕ) : ℕ :=
  if decide (c = 0) then 1
  else if decide (c % 3 = 0) then c / 3 - 1
  else c / 3

private theorem extOpOfCode_toNat (c : ℕ) : (extOpOfCode c).toNat = c := by
  dsimp only [extOpOfCode]
  split_ifs <;> simp [Unbounded.ExtOp.toNat] <;> omega

private theorem extOpOfCode_arity (c : ℕ) : (extOpOfCode c).arity = extArityOfCode c := by
  simp only [extOpOfCode, extArityOfCode, decide_eq_true_eq]
  split_ifs <;> simp [Unbounded.ExtOp.arity, Unbounded.Op.arity] <;> omega

@[simp] private theorem extOpOfCode_zero : extOpOfCode 0 = .ac .not := rfl

@[simp] private theorem extOpOfCode_and (m : ℕ) : extOpOfCode (3 * m + 1) = .ac (.and m) := by
  simp [extOpOfCode, show (3 * m + 1) % 3 = 1 by omega, show (3 * m + 1) / 3 = m by omega]

@[simp] private theorem extOpOfCode_or (m : ℕ) : extOpOfCode (3 * m + 2) = .ac (.or m) := by
  simp [extOpOfCode, show (3 * m + 2) % 3 = 2 by omega, show (3 * m + 2) / 3 = m by omega]

@[simp] private theorem extOpOfCode_gate (m : ℕ) : extOpOfCode (3 * m + 3) = .gate m := by
  simp [extOpOfCode, show (3 * m + 3) % 3 = 0 by omega, show (3 * m + 3) / 3 = m + 1 by omega]

@[simp] private theorem extArityOfCode_zero : extArityOfCode 0 = 1 := rfl

@[simp] private theorem extArityOfCode_and (m : ℕ) : extArityOfCode (3 * m + 1) = m := by
  rw [← extOpOfCode_arity, extOpOfCode_and]

@[simp] private theorem extArityOfCode_or (m : ℕ) : extArityOfCode (3 * m + 2) = m := by
  rw [← extOpOfCode_arity, extOpOfCode_or]

@[simp] private theorem extArityOfCode_gate (m : ℕ) : extArityOfCode (3 * m + 3) = m := by
  rw [← extOpOfCode_arity, extOpOfCode_gate]

private theorem extArityOfCode_inSpace :
    ComputableInSpace extArityOfCode encNat encNat (fun n => (encNat n).length) := by
  space [extArityOfCode]

private theorem extOpOfCode_arity_le {c M : ℕ} (hM : 1 ≤ M) (hc : c ≤ 3 * M + 3) :
    (extOpOfCode c).arity ≤ M := by
  rw [extOpOfCode_arity]
  simp only [extArityOfCode, decide_eq_true_eq]
  split_ifs <;> omega

private structure GateLayer (selfL : ℕ) where
  opCode : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  wire : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  hop_bound : ∀ N a b c d, opCode N a b c d ≤ 3 * (2 * N + 5) + 3
  hwires : ∀ N a b c d j, a < N + 4 → b < N + 4 → c < N + 4 → d < N + 4 →
    j < extArityOfCode (opCode N a b c d) →
    wire N a b c d j < N ∨
      ∃ l' a' b' c' d', l' < selfL ∧ a' < N + 4 ∧ b' < N + 4 ∧ c' < N + 4 ∧ d' < N + 4 ∧
        wire N a b c d j = wire4 N l' a' b' c' d'
  hop : ComputableInSpace (fun u : U5 => opCode u.1.1 u.1.2 u.2.1.1 u.2.1.2 u.2.2)
    encU5 encNat fun u => (encU5 u).length
  hwire : ComputableInSpace
    (fun u : U5 × ℕ => wire u.1.1.1 u.1.1.2 u.1.2.1.1 u.1.2.1.2 u.1.2.2 u.2)
    (encProd encU5 encNat) encNat fun u => (encProd encU5 encNat u).length

private def GateLayer.op {selfL : ℕ} (L : GateLayer selfL) (N a b c d : ℕ) : Unbounded.ExtOp :=
  extOpOfCode (L.opCode N a b c d)

private inductive MaxTCQuery where
  | shape
  | shapeB (B : ℕ)
  | indicatorLen
  | indicatorBit
  | boundedLen (B : ℕ)
  | boundedBit (B : ℕ)

private def MaxTCQuery.bound? : MaxTCQuery → Option ℕ
  | .shapeB B | .boundedLen B | .boundedBit B => some B
  | _ => none

private theorem hwires_wire4 {N selfL l' a' b' c' d' : ℕ}
    (hl : l' < selfL) (ha : a' < N + 4) (hb : b' < N + 4) (hc : c' < N + 4) (hd : d' < N + 4) :
    wire4 N l' a' b' c' d' < N ∨
      ∃ l a b c d, l < selfL ∧ a < N + 4 ∧ b < N + 4 ∧ c < N + 4 ∧ d < N + 4 ∧
        wire4 N l' a' b' c' d' = wire4 N l a b c d :=
  Or.inr ⟨l', a', b', c', d', hl, ha, hb, hc, hd, rfl⟩

private def layer0 : GateLayer 0 where
  opCode N a b _ _ :=
    if decide (a = 0) then opAnd 0 else if decide (a = 1) then opOr 0
    else if decide (a = 2) then (if decide (b < N) then opNot else opOr 0) else opOr 0
  wire _ _ b _ _ _ := b
  hop_bound _ _ _ _ _ := by
    dsimp only [opAnd, opOr, opNot]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj
    split_ifs at hj <;> simp at hj
    left
    omega
  hop := by space
  hwire := by space

private def layer1 : GateLayer 1 where
  opCode N a b c d :=
    if decide (a = 0) then (if decide (b < N) then opAnd (b + 1) else opOr 0)
    else if decide (a = 1) then
      (if decide (b < c) then (if decide (c < N) then
        (if decide ((c - b) % 2 = 1) then opAnd (c - b + 1) else opOr 0) else opOr 0) else opOr 0)
    else if decide (a = 2) then
      (if decide (b < N) then (if decide (c < N) then
        (if decide (b + d < N) then (if decide (c + d < N) then opAnd 2 else opOr 0)
        else opOr 0) else opOr 0) else opOr 0)
    else if decide (a = 3) then
      (if decide (b < N) then (if decide (c < N) then
        (if decide (b + d < N) then (if decide (c + d < N) then opAnd 2 else opOr 0)
        else opOr 0) else opOr 0) else opOr 0)
    else opOr 0
  wire N a b c d j :=
    if decide (a = 0) then (if decide (j < b) then j else negInputW N b)
    else if decide (a = 1) then
      (if decide (j = 0) then negInputW N b
       else if decide (j < c - b) then b + j else negInputW N c)
    else if decide (a = 2) then (if decide (j = 0) then b + d else c + d)
    else (if decide (j = 0) then negInputW N (b + d) else negInputW N (c + d))
  hop_bound _ _ _ _ _ := by
    dsimp only [opAnd, opOr]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj ⊢
    split_ifs at hj <;> simp at hj <;>
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  hwire := by space [negInputW, wire4, pack4, stride4]

private def layer2 : GateLayer 2 where
  opCode N a b c d :=
    if decide (a = 0) then (if decide (b < N) then opOr b else opOr 0)
    else if decide (a = 1) then
      (if decide (b < N) then (if decide (c < N) then
        (if decide (d < N) then opOr 2 else opOr 0) else opOr 0) else opOr 0)
    else if decide (a = 2) then opOr N else opOr 0
  wire N a b c d j :=
    if decide (a = 0) then wire4 N 1 1 j b 0
    else if decide (a = 1) then (if decide (j = 0) then wire4 N 1 2 b c d else wire4 N 1 3 b c d)
    else (if decide (2 * j + 1 < N) then wire4 N 1 0 (2 * j) 0 0 else constFalseW N)
  hop_bound _ _ _ _ _ := by
    dsimp only [opOr]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj ⊢
    split_ifs at hj <;> simp at hj <;>
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  hwire := by space [constFalseW, wire4, pack4, stride4]

private def layer3 : GateLayer 3 where
  opCode N a b c _ :=
    if decide (a = 0) then (if decide (b < N) then opNot else opOr 0)
    else if decide (a = 1) then (if decide (0 < b) then (if decide (b < N) then opOr 2 else opOr 0)
      else opOr 0)
    else if decide (a = 2) then opOr (N - 1)
    else if decide (a = 3) then
      (if decide (b < N + 1) then
        (if decide (c < N + 1) then opGate (2 * N) else opOr 0) else opOr 0)
    else opOr 0
  wire N a b c _ j :=
    if decide (a = 0) then wire4 N 2 0 b 0 0
    else if decide (a = 1) then
      (if decide (j = 0) then wire4 N 1 0 (b - 1) 0 0 else wire4 N 2 0 (b - 1) 0 0)
    else if decide (a = 2) then wire4 N 2 0 j 0 0
    else (if decide (j < b) then wire4 N 2 0 j 0 0
          else if decide (j < b + (N - c)) then constTrueW N else constFalseW N)
  hop_bound _ _ _ _ _ := by
    dsimp only [opNot, opOr, opGate]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj ⊢
    split_ifs at hj <;> simp at hj <;>
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  hwire := by space [constTrueW, constFalseW, wire4, pack4, stride4]

private def layer4 : GateLayer 4 where
  opCode N a b c _ :=
    if decide (a = 0) then
      (if decide (0 < b) then (if decide (b < c) then
        (if decide (c < N) then opAnd (c - b + 2) else opOr 0) else opOr 0) else opOr 0)
    else if decide (a = 1) then
      (if decide (b < N + 1) then (if decide (c < N + 1) then opNot else opOr 0) else opOr 0)
    else if decide (a = 2) then
      (if decide (0 < b) then (if decide (b + 3 < c) then
        (if decide (c < N) then (if decide ((c - b) % 2 = 0) then opAnd 2 else opOr 0)
        else opOr 0) else opOr 0) else opOr 0)
    else opOr 0
  wire N a b c _ j :=
    if decide (a = 0) then
      (if decide (j = 0) then wire4 N 3 1 b 0 0
       else if decide (j = 1) then wire4 N 2 0 c 0 0
       else wire4 N 3 0 (b + (j - 2)) 0 0)
    else if decide (a = 1) then wire4 N 3 3 b c 0
    else (if decide (j = 0) then negInputW N (b + 1) else c - 1)
  hop_bound _ _ _ _ _ := by
    dsimp only [opAnd, opOr, opNot]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj ⊢
    split_ifs at hj <;> simp at hj <;>
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  hwire := by space [negInputW, wire4, pack4, stride4]

private def layer5 : GateLayer 5 where
  opCode N a b c d :=
    if decide (a < N) then (if decide (0 < b) then (if decide (b < c) then (if decide (c < N) then
      (if decide (2 < d) then (if decide (d < c - b) then (if decide (d % 2 = 1) then
        (if decide (a + (c - b) < N) then opAnd ((c - b - d) + 2) else opOr 0)
      else opOr 0) else opOr 0) else opOr 0) else opOr 0) else opOr 0) else opOr 0) else opOr 0
  wire N a b c d j :=
    if decide (j = 0) then negInputW N (a + d)
    else if decide (j = 1) then b + d
    else if decide (d + (j - 1) < c - b) then
      (if decide ((d + (j - 1)) % 2 = 1) then wire4 N 2 1 a b (d + (j - 1)) else constTrueW N)
    else constTrueW N
  hop_bound _ _ _ _ _ := by
    dsimp only [opAnd, opOr]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj ⊢
    split_ifs at hj <;> simp at hj
    first
    | (left; omega)
    | (split_ifs <;> first
        | (left; omega)
        | (apply hwires_wire4 <;> omega))
  hop := by space
  hwire := by space [negInputW, constTrueW, wire4, pack4, stride4]

private def layer6 : GateLayer 6 where
  opCode N a b c d :=
    if decide (a = 0) then
      (if decide (b < N) then (if decide (0 < c) then (if decide (c < d) then
        (if decide (d < N) then
          (if decide (b = c) then opOr 0
           else if decide (b + (d - c) < N) then opOr (d - c) else opOr 0)
        else opOr 0) else opOr 0) else opOr 0) else opOr 0)
    else if decide (a = 1) then
      (if decide (0 < b) then
        (if decide (b < c) then (if decide (c < N) then opNot else opOr 0) else opOr 0)
      else opOr 0)
    else if decide (a = 2) then
      (if decide (0 < b) then
        (if decide (b < c) then (if decide (c < N) then opNot else opOr 0) else opOr 0)
      else opOr 0)
    else if decide (a = 3) then (if decide (b < N) then opOr N else opOr 0)
    else opOr 0
  wire N a b c d j :=
    if decide (a = 0) then
      (if decide (2 < j) then (if decide (j % 2 = 1) then wire4 N 5 b c d j else constFalseW N)
       else constFalseW N)
    else if decide (a = 1) then wire4 N 4 0 b c 0
    else if decide (a = 2) then wire4 N 4 2 b c 0
    else (if decide (0 < j) then (if decide (j + b < N) then wire4 N 4 0 j (j + b) 0
          else constFalseW N) else constFalseW N)
  hop_bound _ _ _ _ _ := by
    dsimp only [opOr, opNot]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj ⊢
    split_ifs at hj <;> simp at hj <;>
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  hwire := by space [constFalseW, wire4, pack4, stride4]

private def layer7 : GateLayer 7 where
  opCode N a b c d :=
    if decide (a = 0) then
      (if decide (0 < b) then
        (if decide (b < c + 1) then (if decide (c < N) then opAnd 2 else opOr 0) else opOr 0)
      else opOr 0)
    else if decide (a = 1) then (if decide (b < N + 1) then opOr N else opOr 0)
    else if decide (a = 2) then
      (if decide (b < N) then (if decide (0 < c) then (if decide (c < d) then
        (if decide (d < N) then opOr 2 else opOr 0) else opOr 0) else opOr 0) else opOr 0)
    else if decide (a = 3) then
      (if decide (b < N + 1) then (if decide (c < N) then opAnd 2 else opOr 0) else opOr 0)
    else opOr 0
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
  hop_bound _ _ _ _ _ := by
    dsimp only [opAnd, opOr]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj ⊢
    split_ifs at hj <;> simp at hj <;>
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  hwire := by space [constTrueW, constFalseW, wire4, pack4, stride4]


private def layer8 (bound? : Option ℕ) : GateLayer 8 where
  opCode N a b c _ :=
    if decide (a = 0) then (if decide (b < N) then opOr N else opOr 0)
    else if decide (a = 1) then (if decide (b < N + 1) then opNot else opOr 0)
    else if decide (a = 2) then
      (if decide (0 < b) then (if decide (b < c) then (if decide (c < N) then opAnd N else opOr 0)
        else opOr 0) else opOr 0)
    else if decide (a = 3) then
      match bound? with
      | some B =>
        if decide (0 < b) then (if decide (b < c) then (if decide (c < N) then
          (if decide (c - b = 2 * (B.size + 1)) then opAnd B.size else opOr 0)
          else opOr 0) else opOr 0) else opOr 0
      | none => opOr 0
    else opOr 0
  wire N a b c _ j :=
    if decide (a = 0) then wire4 N 7 0 b j 0
    else if decide (a = 1) then wire4 N 7 1 b 0 0
    else if decide (a = 2) then wire4 N 7 2 j b c
    else match bound? with
      | some B =>
        if B.testBit j then b + 3 + 2 * j else negInputW N (b + 3 + 2 * j)
      | none => 0
  hop_bound _ _ _ _ _ := by
    dsimp only [opOr, opNot, opAnd]
    cases bound? <;> dsimp only <;> simp only [decide_eq_true_eq] <;> split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    cases bound? <;> dsimp only at hj ⊢
    all_goals
      simp only [decide_eq_true_eq] at hj ⊢
      split_ifs at hj <;> simp at hj <;>
        first
        | (left; omega)
        | (split_ifs <;> first
            | (left; omega)
            | (apply hwires_wire4 <;> omega))
  hop := by
    cases bound? with
    | none => dsimp only; space
    | some _ => dsimp only; space
  hwire := by
    cases bound? with
    | none => dsimp only; space [wire4, pack4, stride4]
    | some _ => dsimp only; space [negInputW, wire4, pack4, stride4]

private def layer9 (bound? : Option ℕ) : GateLayer 9 where
  opCode N a b c d :=
    if decide (a = 0) then opOr N
    else if decide (a = 1) then
      (if decide (0 < b) then
        (if decide (b < c) then (if decide (c < N) then opAnd 3 else opOr 0) else opOr 0)
      else opOr 0)
    else if decide (a = 2) then
      match bound? with
      | some B =>
        if decide (0 < b) then (if decide (b < c) then (if decide (c < N) then
          (if decide (c - b = 2 * (B.size + 1)) then (if decide (d < B.size) then
            (if B.testBit d then opAnd (B.size - d) else opOr 0)
          else opOr 0) else opOr 0) else opOr 0) else opOr 0) else opOr 0
      | none => opOr 0
    else opOr 0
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
  hop_bound _ _ _ _ _ := by
    dsimp only [opOr, opAnd]
    cases bound? <;> dsimp only <;> simp only [decide_eq_true_eq] <;> split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    cases bound? <;> dsimp only at hj ⊢
    all_goals
      simp only [decide_eq_true_eq] at hj ⊢
      split_ifs at hj <;> simp at hj <;>
        first
        | (left; omega)
        | (split_ifs <;> first
            | (left; omega)
            | (apply hwires_wire4 <;> omega))
  hop := by
    cases bound? with
    | none => dsimp only; space
    | some _ => dsimp only; space
  hwire := by
    cases bound? with
    | none => dsimp only; space [wire4, pack4, stride4]
    | some _ => dsimp only; space [negInputW, wire4, pack4, stride4]

private def layer10 (bound? : Option ℕ) : GateLayer 10 where
  opCode N a b c _ :=
    if decide (a = 0) then opNot
    else if decide (a = 1) then
      (if decide (0 < b) then (if decide (b < N) then opOr N else opOr 0) else opOr 0)
    else if decide (a = 2) then (if decide (b < N) then opOr N else opOr 0)
    else if decide (a = 3) then
      match bound? with
      | some B =>
        if decide (0 < b) then (if decide (b < c) then (if decide (c < N) then
          (if decide (c - b < 2 * (B.size + 1)) then opAnd 0
           else if decide (c - b = 2 * (B.size + 1)) then opOr (B.size + 1) else opOr 0)
        else opOr 0) else opOr 0) else opOr 0
      | none => opOr 0
    else opOr 0
  wire N a b c _ j :=
    if decide (a = 0) then wire4 N 9 0 0 0 0
    else if decide (a = 1) then wire4 N 9 1 b j 0
    else if decide (a = 2) then wire4 N 9 1 j b 0
    else match bound? with
      | some B => if decide (j = B.size) then wire4 N 8 3 b c 0 else wire4 N 9 2 b c j
      | none => 0
  hop_bound _ _ _ _ _ := by
    dsimp only [opNot, opOr, opAnd]
    cases bound? <;> dsimp only <;> simp only [decide_eq_true_eq] <;> split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    cases bound? <;> dsimp only at hj ⊢
    all_goals
      simp only [decide_eq_true_eq] at hj ⊢
      split_ifs at hj <;> simp at hj <;>
        first
        | (left; omega)
        | (split_ifs <;> first
            | (left; omega)
            | (apply hwires_wire4 <;> omega))
  hop := by
    cases bound? with
    | none => dsimp only; space
    | some _ => dsimp only; space
  hwire := by
    cases bound? with
    | none => dsimp only; space [wire4, pack4, stride4]
    | some _ => dsimp only; space [wire4, pack4, stride4]

private def layer11 : GateLayer 11 where
  opCode N a b c _ :=
    if decide (a = 0) then opOr N
    else if decide (a = 1) then
      (if decide (0 < b) then
        (if decide (b < c) then (if decide (c < N) then opNot else opOr 0) else opOr 0)
      else opOr 0)
    else if decide (a = 2) then
      (if decide (b < N) then (if decide (c < N) then opAnd 2 else opOr 0) else opOr 0)
    else opOr 0
  wire N a b c _ j :=
    if decide (a = 0) then wire4 N 10 1 j 0 0
    else if decide (a = 1) then wire4 N 10 3 b c 0
    else (if decide (j = 0) then wire4 N 10 2 b 0 0 else wire4 N 7 3 b c 0)
  hop_bound _ _ _ _ _ := by
    dsimp only [opOr, opNot, opAnd]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj ⊢
    split_ifs at hj <;> simp at hj <;>
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  hwire := by space [wire4, pack4, stride4]

private def layer12 : GateLayer 12 where
  opCode N a b c _ :=
    if decide (a = 0) then opAnd 5
    else if decide (a = 1) then
      (if decide (0 < b) then
        (if decide (b < c) then (if decide (c < N) then opAnd 2 else opOr 0) else opOr 0)
      else opOr 0)
    else if decide (a = 2) then (if decide (b < N) then opOr N else opOr 0)
    else opOr 0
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
  hop_bound _ _ _ _ _ := by
    dsimp only [opAnd, opOr]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj ⊢
    split_ifs at hj <;> simp at hj <;>
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  hwire := by space [constFalseW, wire4, pack4, stride4]

private def layer13 : GateLayer 13 where
  opCode N a b _ _ :=
    if decide (a = 0) then (if decide (b < N) then opOr N else opOr 0)
    else if decide (a = 1) then (if decide (2 * b + 1 < N) then opAnd 2 else opOr 0)
    else if decide (a = 2) then (if decide (2 * b + 1 < N) then opAnd 2 else opOr 0)
    else if decide (a = 3) then (if decide (2 * b + 1 < N) then opAnd 3 else opOr 0)
    else opOr 0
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
  hop_bound _ _ _ _ _ := by
    dsimp only [opOr, opAnd]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj ⊢
    split_ifs at hj <;> simp at hj <;>
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  hwire := by space [constTrueW, constFalseW, wire4, pack4, stride4, delimit2BitNat]

private def layer14 : GateLayer 14 where
  opCode N a b c d :=
    if decide (2 * a < b) then (if decide (b < c) then (if decide (c < N) then
      (if decide (d < N) then (if decide (2 * (b - (2 * a + 1)) + 3 * d < a + 1) then
        (if decide (a < 2 * (b - (2 * a + 1)) + 3 * d + 2 * (c - b + 1) + 3) then
          opAnd 3 else opOr 0)
      else opOr 0) else opOr 0) else opOr 0) else opOr 0) else opOr 0
  wire N a b c d j :=
    if decide (j = 0) then wire4 N 4 0 b c 0
    else if decide (j = 1) then wire4 N 7 3 b d 0
    else
      let off := a - (2 * (b - (2 * a + 1)) + 3 * d)
      if decide (off < 2 * (c - b + 1)) then
        (if decide (off % 2 = 1) then b + off / 2 else constTrueW N)
      else if decide (off < 2 * (c - b + 1) + 2) then constTrueW N
      else constFalseW N
  hop_bound _ _ _ _ _ := by
    dsimp only [opAnd, opOr]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj ⊢
    split_ifs at hj <;> simp at hj
    first
    | (left; omega)
    | (split_ifs <;> first
        | (left; omega)
        | (apply hwires_wire4 <;> omega))
  hop := by space
  hwire := by space [constTrueW, constFalseW, wire4, pack4, stride4]

private def layer15 : GateLayer 15 where
  opCode N a _ _ _ := if decide (a < 4) then opOr N else opOr 0
  wire N a _ _ _ j :=
    if decide (a = 0) then wire4 N 13 0 j 0 0
    else if decide (a = 1) then wire4 N 13 1 j 0 0
    else if decide (a = 2) then wire4 N 13 2 j 0 0
    else wire4 N 13 3 j 0 0
  hop_bound _ _ _ _ _ := by
    dsimp only [opOr]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj ⊢
    split_ifs at hj <;> simp at hj
    first
    | (left; omega)
    | (split_ifs <;> first
        | (left; omega)
        | (apply hwires_wire4 <;> omega))
  hop := by space
  hwire := by space [wire4, pack4, stride4]

private def layer16 : GateLayer 16 where
  opCode N a b c d :=
    if decide (a = 0) then opNot
    else if decide (a = 1) then
      (if decide (b < N) then
        (if decide (c < N) then (if decide (d < N) then opOr N else opOr 0) else opOr 0)
      else opOr 0)
    else if decide (a = 2) then (if decide (2 * b + 1 < N) then opAnd 2 else opOr 0)
    else opOr 0
  wire N a b c d j :=
    if decide (a = 0) then wire4 N 15 0 0 0 0
    else if decide (a = 1) then wire4 N 14 b c d j
    else
      if decide (j = 0) then wire4 N 1 0 (2 * b) 0 0
      else
        let pref := 2 * (N - (2 * b + 1))
        if decide (b < pref) then constTrueW N
        else if decide ((b - pref) / 3 + 1 < N + 1) then wire4 N 3 3 N ((b - pref) / 3 + 1) 0
        else constFalseW N
  hop_bound _ _ _ _ _ := by
    dsimp only [opNot, opOr, opAnd]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj ⊢
    split_ifs at hj <;> simp at hj <;>
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  hwire := by space [constTrueW, constFalseW, wire4, pack4, stride4]

private def layer17 : GateLayer 17 where
  opCode N a b c _ :=
    if decide (a = 0) then opAnd 2
    else if decide (a = 1) then
      (if decide (b < N) then (if decide (c < N) then opOr N else opOr 0) else opOr 0)
    else if decide (a = 2) then opOr N
    else opOr 0
  wire N a b c _ j :=
    if decide (a = 0) then (if decide (j = 0) then wire4 N 12 0 0 0 0 else wire4 N 16 0 0 0 0)
    else if decide (a = 1) then wire4 N 16 1 b c j
    else (if decide (2 * j + 1 < N) then wire4 N 16 2 j 0 0 else constFalseW N)
  hop_bound _ _ _ _ _ := by
    dsimp only [opAnd, opOr]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj ⊢
    split_ifs at hj <;> simp at hj <;>
      first
      | (left; omega)
      | (split_ifs <;> first
          | (left; omega)
          | (apply hwires_wire4 <;> omega))
  hop := by space
  hwire := by space [constFalseW, wire4, pack4, stride4]

private def layer18 : GateLayer 18 where
  opCode N a b _ _ :=
    if decide (a = 0) then (if decide (b < N) then opOr N else opOr 0) else opOr 0
  wire N _ b _ _ j := wire4 N 17 1 b j 0
  hop_bound _ _ _ _ _ := by
    dsimp only [opOr]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj
    split_ifs at hj <;> simp at hj
    apply hwires_wire4 <;> omega
  hop := by space
  hwire := by space [wire4, pack4, stride4]

private def layer19 : GateLayer 19 where
  opCode N a b _ _ := if decide (a = 0) then (if decide (2 * b + 1 < N) then opAnd 2 else opOr 0)
    else opOr 0
  wire N _ b _ _ j := if decide (j = 0) then wire4 N 1 0 (2 * b) 0 0 else wire4 N 18 0 b 0 0
  hop_bound _ _ _ _ _ := by
    dsimp only [opAnd, opOr]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj ⊢
    split_ifs at hj <;> simp at hj
    split_ifs <;> apply hwires_wire4 <;> omega
  hop := by space
  hwire := by space [wire4, pack4, stride4]

private def layer20 : GateLayer 20 where
  opCode N a _ _ _ := if decide (a = 0) then opOr N else opOr 0
  wire N _ _ _ _ j := if decide (2 * j + 1 < N) then wire4 N 19 0 j 0 0 else constFalseW N
  hop_bound _ _ _ _ _ := by
    dsimp only [opOr]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj ⊢
    split_ifs at hj <;> simp at hj
    split_ifs <;> apply hwires_wire4 <;> omega
  hop := by space
  hwire := by space [constFalseW, wire4, pack4, stride4]

private def layer21 (q : MaxTCQuery) : GateLayer 21 where
  opCode _ a _ _ _ := if decide (a = 0) then opAnd 2 else opOr 0
  wire N _ _ _ _ j :=
    if decide (j = 0) then
      match q.bound? with
      | some _ => wire4 N 17 0 0 0 0
      | none => wire4 N 12 0 0 0 0
    else match q with
      | .shape | .shapeB _ => wire4 N 15 1 0 0 0
      | .indicatorLen => wire4 N 15 2 0 0 0
      | .indicatorBit => wire4 N 15 3 0 0 0
      | .boundedLen _ => wire4 N 17 2 0 0 0
      | .boundedBit _ => wire4 N 20 0 0 0 0
  hop_bound _ _ _ _ _ := by
    dsimp only [opAnd, opOr]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  hwires _ _ _ _ _ _ _ _ _ _ hj := by
    simp only [decide_eq_true_eq] at hj ⊢
    split_ifs at hj <;> simp at hj
    split_ifs
    · cases q.bound? <;> apply hwires_wire4 <;> omega
    · cases q <;> apply hwires_wire4 <;> omega
  hop := by space
  hwire := by
    cases q <;> dsimp only [MaxTCQuery.bound?] <;> space [wire4, pack4, stride4]

private def getLayer (q : MaxTCQuery) (l : ℕ) : Σ k, GateLayer k :=
  match l with
  | 0 => ⟨0, layer0⟩ | 1 => ⟨1, layer1⟩ | 2 => ⟨2, layer2⟩ | 3 => ⟨3, layer3⟩
  | 4 => ⟨4, layer4⟩ | 5 => ⟨5, layer5⟩ | 6 => ⟨6, layer6⟩ | 7 => ⟨7, layer7⟩
  | 8 => ⟨8, layer8 q.bound?⟩ | 9 => ⟨9, layer9 q.bound?⟩ | 10 => ⟨10, layer10 q.bound?⟩
  | 11 => ⟨11, layer11⟩ | 12 => ⟨12, layer12⟩ | 13 => ⟨13, layer13⟩
  | 14 => ⟨14, layer14⟩ | 15 => ⟨15, layer15⟩ | 16 => ⟨16, layer16⟩
  | 17 => ⟨17, layer17⟩ | 18 => ⟨18, layer18⟩ | 19 => ⟨19, layer19⟩
  | 20 => ⟨20, layer20⟩ | _ => ⟨21, layer21 q⟩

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

private theorem getLayer_min (q : MaxTCQuery) (l : ℕ) : getLayer q (min l 21) = getLayer q l := by
  by_cases hl : l ≤ 21
  · rw [Nat.min_eq_left hl]
  · rw [Nat.min_eq_right (by omega), getLayer_21, getLayer_ge_21 q (by omega)]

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
  dsimp [maxTCOp, GateLayer.op] at hj
  rw [extOpOfCode_arity] at hj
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
  have hc := (getLayer q (layerIdx g N)).2.hop_bound N (coordA g N) (coordB g N)
    (coordC g N) (coordD g N)
  dsimp [maxTCOp, GateLayer.op]
  rw [extOpOfCode_toNat]
  have har := extOpOfCode_arity_le (by omega : 1 ≤ 2 * N + 5) hc
  omega

private theorem extractU5_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ => ((p.1, coordA p.2 p.1),
      ((coordB p.2 p.1, coordC p.2 p.1), coordD p.2 p.1)))
      (encProd encNat encNat) encU5 (fun p => (encProd encNat encNat p).length) := by
  space [coordA, coordB, coordC, coordD, stride4]

private theorem dispatchLayer {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (extract : β → α × ℕ)
    (hext : ComputableInSpace extract encB (encProd encA encNat) fun p => (encB p).length)
    (layer : ℕ → α → ℕ)
    (hlayer : ∀ l ≤ 21, ComputableInSpace (layer l) encA encNat fun v => (encA v).length)
    (f : β → ℕ) (hf : ∀ p, f p = layer (min (extract p).2 21) (extract p).1) :
    ComputableInSpace f encB encNat fun p => (encB p).length := by
  let fs : List (α → ℕ) := (List.range 21).map layer
  have hdisp := ComputableInSpace.dispatch (encB := encNat) fs (layer 21)
    (fun (g : α → ℕ) (v : α × ℕ) => g v.1)
    (fun g hg => ?_) (ComputableInSpace.snd encA encNat)
  · refine (ComputableInSpace.budget_comp_linear hdisp hext).of_enc_eq fun p => ?_
    apply congrArg encNat
    rw [hf p]
    dsimp only [fs]
    by_cases hl : (extract p).2 < 21
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl,
        Option.map_some, Option.getD_some, Nat.min_eq_left hl.le]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by simp; omega),
        Option.map_none, Option.getD_none, Nat.min_eq_right (Nat.le_of_not_lt hl)]
  · rcases List.mem_cons.mp hg with rfl | hmem
    · exact ComputableInSpace.budget_comp_linear (hlayer 21 le_rfl)
        (ComputableInSpace.fst encA encNat)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hmem
      rw [List.mem_range] at hl
      exact ComputableInSpace.budget_comp_linear (hlayer l (by omega))
        (ComputableInSpace.fst encA encNat)

private theorem maxTC_hopCode (q : MaxTCQuery) :
    ComputableInSpace (fun p : ℕ × ℕ => (getLayer q (layerIdx p.2 p.1)).2.opCode
        p.1 (coordA p.2 p.1) (coordB p.2 p.1) (coordC p.2 p.1) (coordD p.2 p.1))
      (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length :=
  dispatchLayer
    (fun p : ℕ × ℕ => (((p.1, coordA p.2 p.1), ((coordB p.2 p.1, coordC p.2 p.1),
      coordD p.2 p.1)), layerIdx p.2 p.1))
    (ComputableInSpace.budget_prod extractU5_inSpace (by space [layerIdx, stride4]))
    (fun l u => (getLayer q l).2.opCode u.1.1 u.1.2 u.2.1.1 u.2.1.2 u.2.2)
    (fun l _ => (getLayer q l).2.hop) _ fun p => by dsimp only; rw [getLayer_min]

private theorem maxTC_hopNum (q : MaxTCQuery) :
    ComputableInSpace (fun p : ℕ × ℕ => (maxTCOp q p.1 p.2).toNat)
      (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length :=
  (maxTC_hopCode q).of_enc_eq fun p => by
    dsimp only [maxTCOp, GateLayer.op]
    exact congrArg encNat (extOpOfCode_toNat _)

private theorem maxTC_harity (q : MaxTCQuery) :
    ComputableInSpace (fun p : ℕ × ℕ => (maxTCOp q p.1 p.2).arity)
      (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length :=
  (ComputableInSpace.budget_comp_linear extArityOfCode_inSpace (maxTC_hopCode q)).of_enc_eq
    fun p => by
      dsimp only [maxTCOp, GateLayer.op]
      exact congrArg encNat (extOpOfCode_arity _)

private theorem maxTC_hwireAt (q : MaxTCQuery) :
    ComputableInSpace (fun p : (ℕ × ℕ) × ℕ => maxTCWireAt q p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encNat) encNat) encNat
      fun p => (encProd (encProd encNat encNat) encNat p).length :=
  dispatchLayer
    (fun p : (ℕ × ℕ) × ℕ => (((((p.1.1, coordA p.1.2 p.1.1), ((coordB p.1.2 p.1.1,
      coordC p.1.2 p.1.1), coordD p.1.2 p.1.1)), p.2)), layerIdx p.1.2 p.1.1))
    (ComputableInSpace.budget_prod
      (ComputableInSpace.budget_prod
        (ComputableInSpace.budget_comp_linear extractU5_inSpace
          (ComputableInSpace.fst (encProd encNat encNat) encNat))
        (ComputableInSpace.snd (encProd encNat encNat) encNat))
      (ComputableInSpace.budget_comp_linear
        (by space [layerIdx, stride4] : ComputableInSpace
          (fun p : ℕ × ℕ => layerIdx p.2 p.1) (encProd encNat encNat) encNat
          fun p => (encProd encNat encNat p).length)
        (ComputableInSpace.fst (encProd encNat encNat) encNat)))
    (fun l v => (getLayer q l).2.wire v.1.1.1 v.1.1.2 v.1.2.1.1 v.1.2.1.2 v.1.2.2 v.2)
    (fun l _ => (getLayer q l).2.hwire) _ fun p => by dsimp only [maxTCWireAt]; rw [getLayer_min]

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
  decide (1 ≤ b ∧ b + 4 ≤ c ∧ c < N ∧ (c - b) % 2 = 0) &&
    !xBit x (b + 1) && xBit x (c - 1)

private def pWinsAt {N : ℕ} (x : BitString N) (a b c d : ℕ) : Bool :=
  decide (a < N ∧ 1 ≤ b ∧ b < c ∧ c < N ∧ 3 ≤ d ∧ d < c - b ∧ d % 2 = 1 ∧
    a + (c - b) < N) &&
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
  decide (1 ≤ b ∧ b < c ∧ c < N ∧ c - b = 2 * (B.size + 1) ∧ d < B.size ∧
    B.testBit d = true) &&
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

private def pIndicatorMaxHit {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ p < N, pMaxTermCountEq x p b = true)

private def pBadBAtS (B : ℕ) {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ p < N, pBadFrameB B x b p = true)

private def pShapeQ {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (2 * b + 1 < N) && pFirstFalse x (2 * b) && pCountGe x N (b + 1)

private def pIndicatorLenQ {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (2 * b + 1 < N) && pFirstFalse x (2 * b) && pCountGe x N (b / 17 + 1)

private def pIndicatorBitQ {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (2 * b + 1 < N) && pFirstFalse x (2 * b) && pCountGe x N (b / 17 + 1) &&
    if b % 17 = 7 then pIndicatorMaxHit x (b / 17) else decide (delimit2BitNat (b % 17) = 1)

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

private def evalL (q : MaxTCQuery) (l N : ℕ) (x : BitString N) (a b c d : ℕ) : Bool :=
  match l with
  | 0 => if a = 0 then true else if a = 1 then false
    else if a = 2 ∧ b < N then !xBit x b else false
  | 1 =>
    if a = 0 ∧ b < N then pFirstFalse x b
    else if a = 1 ∧ b < c ∧ c < N ∧ (c - b) % 2 = 1 then pTermSpan x b c
    else if a = 2 ∧ b < N ∧ c < N ∧ b + d < N ∧ c + d < N then
      xBit x (b + d) && xBit x (c + d)
    else if a = 3 ∧ b < N ∧ c < N ∧ b + d < N ∧ c + d < N then
      !xBit x (b + d) && !xBit x (c + d)
    else false
  | 2 => if a = 0 ∧ b < N then pIsTerm x b else if a = 1 ∧ b < N ∧ c < N ∧ d < N then
      pEqBit x b c d else if a = 2 then pValidPrefix x else false
  | 3 =>
    if a = 0 ∧ b < N then !pIsTerm x b else if a = 1 ∧ 1 ≤ b ∧ b < N then pIsStart x b
    else if a = 2 then pTwoOrMore x
    else if a = 3 ∧ b ≤ N ∧ c ≤ N then pCountGe x b c else false
  | 4 =>
    if a = 0 ∧ 1 ≤ b ∧ b < c ∧ c < N then pIsFrame x b c
    else if a = 1 ∧ b ≤ N ∧ c ≤ N then !pCountGe x b c
    else if a = 2 ∧ 1 ≤ b ∧ b + 4 ≤ c ∧ c < N ∧ (c - b) % 2 = 0 then pGoodData x b c
    else false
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
    else if a = 2 ∧ b < N then pIndicatorMaxHit x b else false
  | 13 =>
    if a = 0 ∧ b < N then
      match q.bound? with
      | some B => pBadBAtS B x b
      | none => decide (∃ p < N, pIsFrame x b p = true)
    else if a = 1 ∧ 2 * b + 1 < N then pShapeQ x b
    else if a = 2 ∧ 2 * b + 1 < N then pIndicatorLenQ x b
    else if a = 3 ∧ 2 * b + 1 < N then pIndicatorBitQ x b else false
  | 14 => pBoundedBitCell x a b c d
  | 15 =>
    if a = 0 then
      match q.bound? with
      | some B => pAnyBadB B x
      | none => decide (∃ s < N, ∃ p < N, pIsFrame x s p = true)
    else if a = 1 then decide (∃ k < N, pShapeQ x k = true)
    else if a = 2 then decide (∃ k < N, pIndicatorLenQ x k = true)
    else if a = 3 then decide (∃ k < N, pIndicatorBitQ x k = true) else false
  | 16 =>
    if a = 0 then
      match q.bound? with
      | some B => !pAnyBadB B x
      | none => !decide (∃ s < N, ∃ p < N, pIsFrame x s p = true)
    else if a = 1 ∧ b < N ∧ c < N ∧ d < N then
      decide (∃ t < N, pBoundedBitCell x b c d t = true)
    else if a = 2 ∧ 2 * b + 1 < N then pBoundedLenQ x b else false
  | 17 =>
    if a = 0 then
      pValidCore x &&
        match q.bound? with
        | some B => !pAnyBadB B x
        | none => !decide (∃ s < N, ∃ p < N, pIsFrame x s p = true)
    else if a = 1 ∧ b < N ∧ c < N then
      decide (∃ p < N, decide (∃ t < N, pBoundedBitCell x b c p t = true) = true)
    else if a = 2 then decide (∃ k < N, pBoundedLenQ x k = true) else false
  | 18 =>
    if a = 0 ∧ b < N then
      decide (∃ s < N, decide (∃ p < N,
        decide (∃ t < N, pBoundedBitCell x b s p t = true) = true) = true)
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
        | .shape | .shapeB _ => decide (∃ k < N, pShapeQ x k = true)
        | .indicatorLen => decide (∃ k < N, pIndicatorLenQ x k = true)
        | .indicatorBit => decide (∃ k < N, pIndicatorBitQ x k = true)
        | .boundedLen _ => decide (∃ k < N, pBoundedLenQ x k = true)
        | .boundedBit _ =>
          decide (∃ k < N, 2 * k + 1 < N ∧ pFirstFalse x (2 * k) = true ∧
            decide (∃ s < N, decide (∃ p < N,
              decide (∃ t < N, pBoundedBitCell x k s p t = true) = true) = true) = true)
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

private theorem weight_countGe_split {N b c : ℕ} (hb : b ≤ N) (hc : c ≤ N)
    (f : ℕ → Bool) :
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

private theorem evalGate_op {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) {c' : ℕ} (hc : L.opCode N a b c d = c') :
    Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) =
      Unbounded.extInterpretation majority (extOpOfCode c')
        (fun j => maxVal q N x (L.wire N a b c d j.val)) := by
  change Unbounded.extInterpretation majority (extOpOfCode (L.opCode N a b c d))
      (fun j => maxVal q N x (L.wire N a b c d j.val)) = _
  rw [hc]

private theorem evalGate_or0 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opOr 0) :
    false = Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
      (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_or, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_or]
  exact (decide_eq_false fun ⟨j, _⟩ => Nat.not_lt_zero _ j.isLt).symm

private theorem evalGate_and0 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opAnd 0) :
    true = Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
      (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_and, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_and]
  exact (decide_eq_true fun j => absurd j.isLt (Nat.not_lt_zero _)).symm

private theorem evalGate_not {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opNot) :
    (!maxVal q N x (L.wire N a b c d 0)) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_zero, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_not]
  rfl

private theorem evalGate_and2 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opAnd 2) :
    (maxVal q N x (L.wire N a b c d 0) && maxVal q N x (L.wire N a b c d 1)) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_and, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_and, Bool.eq_iff_iff]
  simp [Fin.forall_fin_two]

private theorem evalGate_or2 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opOr 2) :
    (maxVal q N x (L.wire N a b c d 0) || maxVal q N x (L.wire N a b c d 1)) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_or, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_or, Bool.eq_iff_iff]
  simp [Fin.exists_fin_two]

private theorem evalGate_and3 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opAnd 3) :
    (maxVal q N x (L.wire N a b c d 0) && maxVal q N x (L.wire N a b c d 1) &&
      maxVal q N x (L.wire N a b c d 2)) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_and, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_and, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨h0, h1⟩, h2⟩ j => by fin_cases j <;> assumption,
    fun h => ⟨⟨h 0, h 1⟩, h 2⟩⟩

private theorem evalGate_and5 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opAnd 5) :
    (maxVal q N x (L.wire N a b c d 0) && maxVal q N x (L.wire N a b c d 1) &&
      maxVal q N x (L.wire N a b c d 2) && maxVal q N x (L.wire N a b c d 3) &&
      maxVal q N x (L.wire N a b c d 4)) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_and, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_and, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ j => by fin_cases j <;> assumption,
    fun h => ⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩⟩

private theorem evalGate_or_exists {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (M : ℕ) (hc : L.opCode N a b c d = opOr M)
    (pred : ℕ → Bool) (hw : ∀ j < M, maxVal q N x (L.wire N a b c d j) = pred j) :
    decide (∃ j < M, pred j = true) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_or, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_or, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨j, hj, hp⟩ => ⟨⟨j, hj⟩, (hw j hj).trans hp⟩,
    fun ⟨j, hj⟩ => ⟨j.val, j.isLt, (hw j.val j.isLt).symm.trans hj⟩⟩

private theorem evalGate_and_forall {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (M : ℕ) (hc : L.opCode N a b c d = opAnd M)
    (pred : ℕ → Bool) (hw : ∀ j < M, maxVal q N x (L.wire N a b c d j) = pred j) :
    decide (∀ j < M, pred j = true) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_and, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_and, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact ⟨fun h j => (hw j.val j.isLt).trans (h j.val j.isLt),
    fun h j hj => (hw j hj).symm.trans (h ⟨j, hj⟩)⟩

private theorem evalL_0 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 0 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 0).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 0).2.wire N a b c d j.val)) := by
  rw [getLayer_0]
  rcases eq_or_ne a 0 with rfl | h0
  · rw [← evalGate_and0 layer0 x q (by simp [layer0])]
    simp [evalL]
  rcases eq_or_ne a 1 with rfl | h1
  · rw [← evalGate_or0 layer0 x q (by simp [layer0])]
    simp [evalL]
  by_cases h2 : a = 2 ∧ b < N
  · rw [← evalGate_not layer0 x q (by simp [layer0, h2.1, h2.2])]
    simp [evalL, layer0, h2.1, h2.2, maxVal_lt h2.2]
  · rw [show evalL q 0 N x a b c d = false by
      simp only [evalL]; split_ifs <;> first | rfl | omega]
    refine evalGate_or0 layer0 x q ?_
    dsimp only [layer0]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem pTermSpan_iff_forall {N b c : ℕ} (x : BitString N)
    (hbc : b < c) (hcN : c < N) (hpar : (c - b) % 2 = 1) :
    pTermSpan x b c = decide (∀ j < c - b + 1,
      (if j = 0 then !xBit x b else if j < c - b then xBit x (b + j) else !xBit x c) = true) := by
  rw [Bool.eq_iff_iff]
  simp only [pTermSpan, hbc, hcN, hpar, and_self, decide_true, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ j hj => ?_,
    fun h => ⟨⟨by simpa using h 0 (by omega), ?_⟩, ?_⟩⟩
  · split_ifs with h0 hjc <;> [exact h1; exact h3 (b + j) (by omega) (by omega); exact h2]
  · simpa [show c - b ≠ 0 by omega] using h (c - b) (by omega)
  · exact fun r hbr hrc => by
      simpa [show r - b ≠ 0 by omega, show r - b < c - b by omega,
        show b + (r - b) = r by omega] using h (r - b) (by omega)

private theorem evalL_1_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 1 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 1).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 1).2.wire N 0 b c d j.val)) := by
  rw [getLayer_1]
  by_cases hb : b < N
  · rw [← evalGate_and_forall layer1 x q (b + 1) (by simp [layer1, hb])
        (fun j => if j < b then xBit x j else !xBit x b)
        (fun j _ => by
          dsimp [layer1]
          simp only [decide_eq_true_eq]
          split_ifs with hjb
          · exact maxVal_lt (hjb.trans hb)
          · exact maxVal_negInput q x hb)]
    have hlhs : evalL q 1 N x 0 b c d = pFirstFalse x b := by
      simp only [evalL]
      rw [ite_eq_left ⟨trivial, hb⟩]
    rw [hlhs, Bool.eq_iff_iff]
    simp only [pFirstFalse, hb, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    exact ⟨fun ⟨hx, hr⟩ j hj => by split_ifs with hjb <;> [exact hr j hjb; simp [hx]],
      fun h => ⟨by simpa using h b (by omega),
        fun r hr => by simpa [hr] using h r (by omega)⟩⟩
  · rw [show evalL q 1 N x 0 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 layer1 x q ?_
    simp [layer1, hb]

private theorem evalL_1_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 1 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 1).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 1).2.wire N 1 b c d j.val)) := by
  rw [getLayer_1]
  by_cases hcond : b < c ∧ c < N ∧ (c - b) % 2 = 1
  · rcases hcond with ⟨hbc, hcN, hpar⟩
    rw [← evalGate_and_forall layer1 x q (c - b + 1) (by simp [layer1, hbc, hcN, hpar])
        (fun j => if j = 0 then !xBit x b else if j < c - b then xBit x (b + j) else !xBit x c)
        (fun j _ => by
          dsimp [layer1]
          simp only [decide_eq_true_eq]
          split_ifs
          · exact maxVal_negInput q x (hbc.trans hcN)
          · exact maxVal_lt (by omega)
          · exact maxVal_negInput q x hcN)]
    simpa [evalL, hbc, hcN, hpar] using pTermSpan_iff_forall x hbc hcN hpar
  · rw [show evalL q 1 N x 1 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 layer1 x q ?_
    dsimp only [layer1, opAnd, opOr]
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_1_a23 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (h0 : a ≠ 0) (h1 : a ≠ 1) :
    evalL q 1 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 1).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 1).2.wire N a b c d j.val)) := by
  rw [getLayer_1]
  by_cases hcond : (a = 2 ∨ a = 3) ∧ b < N ∧ c < N ∧ b + d < N ∧ c + d < N
  · rcases hcond with ⟨ha, hb, hc, hbd, hcd⟩
    rw [← evalGate_and2 layer1 x q
      (by rcases ha with rfl | rfl <;> simp [layer1, hb, hc, hbd, hcd])]
    rcases ha with rfl | rfl <;>
      simp [evalL, layer1, hb, hc, hbd, hcd, maxVal_lt hbd, maxVal_lt hcd,
        maxVal_negInput q x hbd, maxVal_negInput q x hcd]
  · rw [show evalL q 1 N x a b c d = false by
      simp only [evalL]
      rw [ite_eq_right (fun h => h0 h.1), ite_eq_right (fun h => h1 h.1),
        ite_eq_right (fun h => hcond ⟨Or.inl h.1, h.2⟩),
        ite_eq_right (fun h => hcond ⟨Or.inr h.1, h.2⟩)]]
    refine evalGate_or0 layer1 x q ?_
    dsimp only [layer1, opAnd, opOr]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_1 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 1 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 1).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 1).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_1_a0 q x
  rcases eq_or_ne a 1 with rfl | h1
  · exact evalL_1_a1 q x
  exact evalL_1_a23 q x h0 h1

private theorem evalL_2_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 2 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 2).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 2).2.wire N 0 b c d j.val)) := by
  rw [getLayer_2]
  by_cases hb : b < N
  · rw [← evalGate_or_exists layer2 x q b (by simp [layer2, hb]) (fun r => pTermSpan x r b)
        (fun r hr => by
          dsimp [layer2]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          by_cases hp : (b - r) % 2 = 1
          · simp [evalL, hb, hr, hp]
          · simp [evalL, pTermSpan, hp])]
    simp [evalL, pIsTerm, hb]
  · rw [show evalL q 2 N x 0 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
    refine evalGate_or0 layer2 x q ?_
    simp [layer2, hb]

private theorem evalL_2_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 2 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 2).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 2).2.wire N 1 b c d j.val)) := by
  rw [getLayer_2]
  by_cases hcond : b < N ∧ c < N ∧ d < N
  · rcases hcond with ⟨hb, hc, hd⟩
    rw [← evalGate_or2 layer2 x q (by simp [layer2, hb, hc, hd])]
    dsimp [layer2]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
      maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    by_cases hbd : b + d < N <;> by_cases hcd : c + d < N <;>
      simp [evalL, pEqBit, hb, hc, hd, hbd, hcd]
    cases xBit x (b + d) <;> cases xBit x (c + d) <;> simp
  · rw [show evalL q 2 N x 1 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
    refine evalGate_or0 layer2 x q ?_
    dsimp only [layer2, opOr]
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_2_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 2 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 2).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 2).2.wire N 2 b c d j.val)) := by
  rw [getLayer_2]
  rw [← evalGate_or_exists layer2 x q N (by simp [layer2])
      (fun j => decide (2 * j + 1 < N) && pFirstFalse x (2 * j))
      (fun j _ => by
        dsimp [layer2]
        simp only [decide_eq_true_eq]
        split_ifs with h2j
        · rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp [evalL, show 2 * j < N by omega, h2j]
        · simp [h2j, maxVal_constFalse])]
  simp [evalL, pValidPrefix, Bool.and_eq_true, decide_eq_true_eq]

private theorem evalL_2 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 2 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 2).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 2).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_2_a0 q x
  rcases eq_or_ne a 1 with rfl | h1
  · exact evalL_2_a1 q x
  rcases eq_or_ne a 2 with rfl | h2
  · exact evalL_2_a2 q x
  rw [getLayer_2]
  rw [show evalL q 2 N x a b c d = false by
    simp only [evalL]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
  refine evalGate_or0 layer2 x q ?_
  simp [layer2, h0, h1, h2]

private theorem evalL_3_a3_wire (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) (hb : b ≤ N) :
    (fun j : Fin (2 * N) => maxVal q N x (layer3.wire N 3 b c d j.val)) =
      fun j : Fin (2 * N) =>
        if j.val < b then pIsTerm x j.val else if j.val < b + (N - c) then true else false :=
  funext fun j => by
    dsimp [layer3]
    simp only [decide_eq_true_eq]
    split_ifs with hj1 hj2
    · rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, hj1.trans_le hb]
    · exact maxVal_constTrue q x
    · exact maxVal_constFalse q x

private theorem evalL_3_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 3 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 3).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 3).2.wire N 3 b c d j.val)) := by
  rw [getLayer_3]
  by_cases hcond : b ≤ N ∧ c ≤ N
  · rcases hcond with ⟨hb, hc⟩
    have hop : layer3.opCode N 3 b c d = opGate (2 * N) := by
      simp [layer3, hb, hc]
    have hlhs : evalL q 3 N x 3 b c d = pCountGe x b c := by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨trivial, hb, hc⟩]
    rw [hlhs, Bool.eq_iff_iff, evalGate_op layer3 x q hop,
      extOpOfCode_gate, Unbounded.extInterpretation_gate, majority_eq_true_iff,
      evalL_3_a3_wire q x hb, weight_countGe_split hb hc]
    simp only [pCountGe, hb, hc, and_self, decide_true, Bool.true_and,
      decide_eq_true_eq, show (2 * N + 1) / 2 = N by omega]
    omega
  · rw [show evalL q 3 N x 3 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 layer3 x q ?_
    dsimp only [layer3, opNot, opOr, opGate]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_3_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 3 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 3).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 3).2.wire N 2 b c d j.val)) := by
  rw [getLayer_3]
  rw [← evalGate_or_exists layer3 x q (N - 1) (by simp [layer3]) (fun j => pIsTerm x j)
      (fun j hj => by
        dsimp [layer3]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp [evalL, show j < N by omega])]
  simp [evalL, pTwoOrMore]

private theorem evalL_3_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 3 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 3).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 3).2.wire N 0 b c d j.val)) := by
  rw [getLayer_3]
  by_cases hb : b < N
  · rw [← evalGate_not layer3 x q (by simp [layer3, hb])]
    dsimp [layer3]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, hb]
  · rw [show evalL q 3 N x 0 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 layer3 x q ?_
    simp [layer3, hb]

private theorem evalL_3_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 3 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 3).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 3).2.wire N 1 b c d j.val)) := by
  rw [getLayer_3]
  by_cases h1c : 1 ≤ b ∧ b < N
  · rw [← evalGate_or2 layer3 x q (by simp [layer3, show 0 < b by omega, h1c.2])]
    dsimp [layer3]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
      maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, pIsStart, h1c.1, h1c.2, show b - 1 < N by omega]
  · rw [show evalL q 3 N x 1 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 layer3 x q ?_
    dsimp only [layer3, opNot, opOr, opGate]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_3 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 3 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 3).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 3).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 3 with rfl | h3
  · exact evalL_3_a3 q x
  rcases eq_or_ne a 2 with rfl | h2
  · exact evalL_3_a2 q x
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_3_a0 q x
  rcases eq_or_ne a 1 with rfl | h1
  · exact evalL_3_a1 q x
  rw [getLayer_3]
  rw [show evalL q 3 N x a b c d = false by
    simp only [evalL]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]]
  refine evalGate_or0 layer3 x q ?_
  simp [layer3, h0, h1, h2, h3]

private theorem pIsFrame_iff_forall {N b c : ℕ} (x : BitString N)
    (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N) :
    pIsFrame x b c = decide (∀ j < c - b + 2,
      (if j = 0 then pIsStart x b else if j = 1 then pIsTerm x c
       else !pIsTerm x (b + (j - 2))) = true) := by
  rw [Bool.eq_iff_iff]
  simp only [pIsFrame, hb0, hbc, hcN, and_self, decide_true, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨⟨hs, ht⟩, hnone⟩ j hj => ?_, fun h => ⟨⟨by simpa using h 0 (by omega),
      by simpa using h 1 (by omega)⟩, fun r hbr hrc => ?_⟩⟩
  · split_ifs with hj0 hj1 <;>
      [exact hs; exact ht; simpa using hnone (b + (j - 2)) (by omega) (by omega)]
  · simpa [show r - b + 2 ≠ 0 by omega, show r - b + 2 ≠ 1 by omega,
      show b + (r - b) = r by omega] using h (r - b + 2) (by omega)

private theorem evalL_4_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 4 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 4).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 4).2.wire N 0 b c d j.val)) := by
  rw [getLayer_4]
  by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N
  · rcases hcond with ⟨hb0, hbc, hcN⟩
    rw [← evalGate_and_forall layer4 x q (c - b + 2)
        (by simp [layer4, show 0 < b by omega, hbc, hcN])
        (fun j => if j = 0 then pIsStart x b else if j = 1 then pIsTerm x c
          else !pIsTerm x (b + (j - 2)))
        fun j hj => by
          dsimp [layer4]
          simp only [decide_eq_true_eq]
          split_ifs <;> rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] <;>
            simp [evalL, hb0, hbc.trans hcN, hcN, show b + (j - 2) < N by omega]]
    simpa [evalL, hb0, hbc, hcN] using pIsFrame_iff_forall x hb0 hbc hcN
  · rw [show evalL q 4 N x 0 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
    refine evalGate_or0 layer4 x q ?_
    dsimp only [layer4, opAnd, opOr, opNot]
    rw [ite_eq_left (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_4_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N)
    (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 4 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 4).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 4).2.wire N 1 b c d j.val)) := by
  rw [getLayer_4]
  by_cases h1c : b ≤ N ∧ c ≤ N
  · rw [← evalGate_not layer4 x q (by simp [layer4, h1c.1, h1c.2])]
    dsimp [layer4]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, h1c.1, h1c.2]
  · rw [show evalL q 4 N x 1 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
    refine evalGate_or0 layer4 x q ?_
    dsimp only [layer4, opAnd, opOr, opNot]
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_4_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 4 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 4).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 4).2.wire N 2 b c d j.val)) := by
  rw [getLayer_4]
  by_cases h2c : 1 ≤ b ∧ b + 4 ≤ c ∧ c < N ∧ (c - b) % 2 = 0
  · rw [← evalGate_and2 layer4 x q
        (by simp [layer4, show 0 < b by omega, show b + 3 < c by omega, h2c.2.2.1, h2c.2.2.2])]
    dsimp [layer4]
    rw [maxVal_negInput q x (by omega), maxVal_lt (by omega)]
    simp [evalL, pGoodData, h2c.1, h2c.2.1, h2c.2.2.1, h2c.2.2.2]
  · rw [show evalL q 4 N x 2 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
    refine evalGate_or0 layer4 x q ?_
    dsimp only [layer4, opAnd, opOr, opNot]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_4 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 4 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 4).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 4).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_4_a0 q x
  rcases eq_or_ne a 1 with rfl | h1
  · exact evalL_4_a1 q x hb hc
  rcases eq_or_ne a 2 with rfl | h2
  · exact evalL_4_a2 q x
  rw [getLayer_4]
  rw [show evalL q 4 N x a b c d = false by
    simp only [evalL]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
  refine evalGate_or0 layer4 x q ?_
  simp [layer4, h0, h1, h2]

private theorem pWinsAt_iff_forall {N a b c d : ℕ} (x : BitString N)
    (ha : a < N) (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N)
    (hd3 : 3 ≤ d) (hdc : d < c - b) (hpar : d % 2 = 1) (hac : a + (c - b) < N) :
    pWinsAt x a b c d = decide (∀ j < c - b - d + 2,
      (if j = 0 then !xBit x (a + d) else if j = 1 then xBit x (b + d)
       else if d + (j - 1) < c - b then
         (if (d + (j - 1)) % 2 = 1 then pEqBit x a b (d + (j - 1)) else true)
       else true) = true) := by
  rw [Bool.eq_iff_iff]
  simp only [pWinsAt, ha, hb0, hbc, hcN, hd3, hdc, hpar, hac, and_self, decide_true, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ j hj => ?_, fun h => ⟨⟨by simpa using h 0 (by omega),
      by simpa using h 1 (by omega)⟩, fun δ' h1 h2 h3 => ?_⟩⟩
  · split_ifs with hj0 hj1 hdl hpl <;>
      first | exact h1 | exact h2 | rfl | simp [pEqBit, ha, hbc.trans hcN,
        show d + (j - 1) < N by omega, show a + (d + (j - 1)) < N by omega,
        show b + (d + (j - 1)) < N by omega, h3 _ hdl (by omega) hpl]
  · have hj := h (δ' - d + 1) (by omega)
    simp only [show δ' - d + 1 ≠ 0 by omega, ↓reduceIte, show δ' - d + 1 ≠ 1 by omega,
      show δ' - d + 1 - 1 = δ' - d by omega, show d + (δ' - d) = δ' by omega, h1, h3,
      pEqBit, ha, hbc.trans hcN, show δ' < N by omega, show a + δ' < N by omega,
      show b + δ' < N by omega, and_self, decide_true, Bool.true_and, decide_eq_true_eq] at hj
    exact hj

private theorem evalL_5_pos (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (ha : a < N) (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N)
    (hd3 : 3 ≤ d) (hdc : d < c - b) (hpar : d % 2 = 1) (hac : a + (c - b) < N) :
    evalL q 5 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 5).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 5).2.wire N a b c d j.val)) := by
  rw [getLayer_5, ← evalGate_and_forall layer5 x q (c - b - d + 2)
      (by simp [layer5, ha, show 0 < b by omega, hbc, hcN, show 2 < d by omega, hdc, hpar, hac])
      (fun j => if j = 0 then !xBit x (a + d) else if j = 1 then xBit x (b + d)
        else if d + (j - 1) < c - b then
          (if (d + (j - 1)) % 2 = 1 then pEqBit x a b (d + (j - 1)) else true) else true)
      fun j hj => by
        dsimp [layer5]
        simp only [decide_eq_true_eq]
        split_ifs <;> first
          | exact maxVal_negInput q x (by omega) | exact maxVal_lt (by omega)
          | exact maxVal_constTrue q x
          | (rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
             simp [evalL, ha, hbc.trans hcN, show d + (j - 1) < N by omega])]
  simpa [evalL] using pWinsAt_iff_forall x ha hb0 hbc hcN hd3 hdc hpar hac

private theorem evalL_5 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 5 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 5).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 5).2.wire N a b c d j.val)) := by
  by_cases hcond : a < N ∧ 1 ≤ b ∧ b < c ∧ c < N ∧
      3 ≤ d ∧ d < c - b ∧ d % 2 = 1 ∧ a + (c - b) < N
  · exact evalL_5_pos q x hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
      hcond.2.2.2.2.1 hcond.2.2.2.2.2.1 hcond.2.2.2.2.2.2.1 hcond.2.2.2.2.2.2.2
  · rw [getLayer_5]
    simp only [evalL, pWinsAt, decide_eq_false hcond, Bool.false_and]
    refine evalGate_or0 layer5 x q ?_
    simp only [layer5, decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_6_a0_pos (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N)
    (hb : b < N + 4) (hc : c < N + 4) (hbN : b < N) (hc0 : 1 ≤ c) (hcd : c < d)
    (hdN : d < N) (hbc : b ≠ c) (hbd : b + (d - c) < N) :
    evalL q 6 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 6).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 6).2.wire N 0 b c d j.val)) := by
  rw [getLayer_6, ← evalGate_or_exists layer6 x q (d - c)
      (by simp [layer6, hbN, show 0 < c by omega, hcd, hdN, hbc, hbd])
      (fun δ => decide (3 ≤ δ ∧ δ % 2 = 1) && pWinsAt x b c d δ) fun δ hdl => by
        dsimp [layer6]
        simp only [decide_eq_true_eq]
        split_ifs with h2d hpd
        · rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp [evalL, show 3 ≤ δ by omega, hpd]
        · simp [hpd, maxVal_constFalse]
        · simp [show ¬ 3 ≤ δ by omega, maxVal_constFalse]]
  simp [evalL, pSameLenBeats, hbN, hc0, hcd, hdN, hbc, hbd, and_assoc]

private theorem evalL_6_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N)
    (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 6 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 6).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 6).2.wire N 0 b c d j.val)) := by
  by_cases hcond : b < N ∧ 1 ≤ c ∧ c < d ∧ d < N ∧ b ≠ c ∧ b + (d - c) < N
  · exact evalL_6_a0_pos q x hb hc hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
      hcond.2.2.2.2.1 hcond.2.2.2.2.2
  · rw [getLayer_6]
    rw [show evalL q 6 N x 0 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 layer6 x q ?_
    dsimp only [layer6, opOr, opNot]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_6_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 6 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 6).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 6).2.wire N 3 b c d j.val)) := by
  rw [getLayer_6]
  by_cases hbN : b < N
  · rw [← evalGate_or_exists layer6 x q N (by simp [layer6, hbN])
        (fun s => decide (1 ≤ s ∧ s + b < N) && pIsFrame x s (s + b)) fun s hs => by
          dsimp [layer6]
          simp only [decide_eq_true_eq]
          split_ifs with hs0 hsb
          · rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
            by_cases hb0 : 0 < b <;> simp [evalL, pIsFrame, show 1 ≤ s by omega,
              hb0, hsb, show s < s + b ↔ 0 < b by omega]
          · simp [hsb, maxVal_constFalse]
          · simp [show ¬ 1 ≤ s by omega, maxVal_constFalse]]
    simp [evalL, pLenExists, hbN, and_assoc]
  · rw [show evalL q 6 N x 3 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 layer6 x q ?_
    simp [layer6, hbN]

private theorem evalL_6_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 6 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 6).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 6).2.wire N 1 b c d j.val)) := by
  rw [getLayer_6]
  by_cases h1c : 1 ≤ b ∧ b < c ∧ c < N
  · rw [← evalGate_not layer6 x q (by simp [layer6, show 0 < b by omega, h1c.2.1, h1c.2.2])]
    dsimp [layer6]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, h1c.1, h1c.2.1, h1c.2.2]
  · rw [show evalL q 6 N x 1 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 layer6 x q ?_
    dsimp only [layer6, opOr, opNot]
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_6_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 6 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 6).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 6).2.wire N 2 b c d j.val)) := by
  rw [getLayer_6]
  by_cases h2c : 1 ≤ b ∧ b < c ∧ c < N
  · rw [← evalGate_not layer6 x q (by simp [layer6, show 0 < b by omega, h2c.2.1, h2c.2.2])]
    dsimp [layer6]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    by_cases h4 : b + 4 ≤ c ∧ (c - b) % 2 = 0 <;>
      simp [evalL, pGoodData, h2c.1, h2c.2.1, h2c.2.2, h4]
  · rw [show evalL q 6 N x 2 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 layer6 x q ?_
    dsimp only [layer6, opOr, opNot]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_6 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 6 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 6).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 6).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_6_a0 q x hb hc
  rcases eq_or_ne a 3 with rfl | h3
  · exact evalL_6_a3 q x
  rcases eq_or_ne a 1 with rfl | h1
  · exact evalL_6_a1 q x
  rcases eq_or_ne a 2 with rfl | h2
  · exact evalL_6_a2 q x
  rw [getLayer_6]
  rw [show evalL q 6 N x a b c d = false by
    simp only [evalL]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]]
  refine evalGate_or0 layer6 x q ?_
  simp [layer6, h0, h1, h2, h3]

private theorem evalL_7_a0_pos (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N)
    (hb0 : 1 ≤ b) (hbc : b ≤ c) (hcN : c < N) :
    evalL q 7 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N 0 b c d j.val)) := by
  rw [getLayer_7, ← evalGate_and2 layer7 x q
      (by simp [layer7, show 0 < b by omega, hbc, hcN])]
  dsimp [layer7]
  by_cases hlt : b < c
  · simp only [hlt, decide_true, ↓reduceIte]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
      maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, pBadFrame, hb0, hbc, hlt, hlt.ne, hcN]
  · obtain rfl : b = c := by omega
    simp only [lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
      maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, pBadFrame, hb0, hcN]

private theorem evalL_7_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 7 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N 0 b c d j.val)) := by
  by_cases hcond : 1 ≤ b ∧ b ≤ c ∧ c < N
  · exact evalL_7_a0_pos q x hcond.1 hcond.2.1 hcond.2.2
  · rw [getLayer_7]
    rw [show evalL q 7 N x 0 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 layer7 x q ?_
    dsimp only [layer7, opAnd, opOr]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_7_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 7 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N 1 b c d j.val)) := by
  rw [getLayer_7]
  by_cases hb : b ≤ N
  · rw [← evalGate_or_exists layer7 x q N (by simp [layer7, hb])
        (fun d' => decide (b ≤ d') && pLenExists x d')
        (fun d' hd' => by
          dsimp [layer7]
          simp only [decide_eq_true_eq]
          split_ifs with hbd
          · rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
            simp [evalL, hd', show b ≤ d' by omega]
          · simp [show ¬ b ≤ d' by omega, maxVal_constFalse])]
    simp [evalL, pLenGe, hb]
  · rw [show evalL q 7 N x 1 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 layer7 x q ?_
    dsimp only [layer7, opAnd, opOr]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_7_a2_pos (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N)
    (hbN : b < N) (hc0 : 1 ≤ c) (hcd : c < d) (hdN : d < N) :
    evalL q 7 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N 2 b c d j.val)) := by
  rw [getLayer_7, ← evalGate_or2 layer7 x q
      (by simp [layer7, hbN, show 0 < c by omega, hcd, hdN])]
  dsimp [layer7]
  by_cases hbeq : b = c
  · subst hbeq
    simp [evalL, pBeatsOrNotFrame, hbN, hc0, hcd, hdN, maxVal_constTrue]
  by_cases hb0 : b = 0
  · subst hb0
    simp [evalL, pBeatsOrNotFrame, hbN, hc0, hcd, hdN, maxVal_constTrue]
  by_cases hbd : b + (d - c) < N
  · simp only [hbeq, hb0, hbd, decide_false, Bool.false_eq_true, decide_true, ↓reduceIte]
    repeat rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, pBeatsOrNotFrame, hbN, hc0, hcd, hdN, hbeq, hb0, hbd, show 1 ≤ b by omega,
      show b < b + (d - c) by omega]
  · simp [evalL, pBeatsOrNotFrame, hbN, hc0, hcd, hdN, hbeq, hb0, hbd,
      maxVal_constTrue, maxVal_constFalse]

private theorem evalL_7_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 7 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N 2 b c d j.val)) := by
  by_cases hcond : b < N ∧ 1 ≤ c ∧ c < d ∧ d < N
  · exact evalL_7_a2_pos q x hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2
  · rw [getLayer_7]
    rw [show evalL q 7 N x 2 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 layer7 x q ?_
    dsimp only [layer7, opAnd, opOr]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_7_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 7 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N 3 b c d j.val)) := by
  rw [getLayer_7]
  by_cases hcond : b ≤ N ∧ c < N
  · rcases hcond with ⟨hb, hcN⟩
    rw [← evalGate_and2 layer7 x q (by simp [layer7, hb, hcN])]
    dsimp [layer7]
    repeat rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    have h7 : evalL q 7 N x 3 b c d = pCountEq x b c := by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨trivial, hb, hcN⟩]
    have h3 : ∀ c' d', c' ≤ N → evalL q 3 N x 3 b c' d' = pCountGe x b c' := fun _ _ hc' => by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨trivial, hb, hc'⟩]
    have h4 : ∀ c' d', c' ≤ N → evalL q 4 N x 1 b c' d' = !pCountGe x b c' := fun _ _ hc' => by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_left ⟨trivial, hb, hc'⟩]
    rw [h7, h3 _ _ (by omega), h4 _ _ (by omega), Bool.eq_iff_iff]
    simp only [pCountEq, pCountGe, hb, hcN, hcN.le, show c + 1 ≤ N by omega,
      and_self, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  · rw [show evalL q 7 N x 3 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 layer7 x q ?_
    dsimp only [layer7, opAnd, opOr]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_7 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 7 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_7_a0 q x
  rcases eq_or_ne a 1 with rfl | h1
  · exact evalL_7_a1 q x
  rcases eq_or_ne a 2 with rfl | h2
  · exact evalL_7_a2 q x
  rcases eq_or_ne a 3 with rfl | h3
  · exact evalL_7_a3 q x
  rw [getLayer_7]
  rw [show evalL q 7 N x a b c d = false by
    simp only [evalL]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]]
  refine evalGate_or0 layer7 x q ?_
  simp [layer7, h0, h1, h2, h3]

private theorem evalL_8_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) (hb : b < N + 4) :
    evalL q 8 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 8).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 8).2.wire N 0 b c d j.val)) := by
  rw [getLayer_8]
  by_cases hbN : b < N
  · rw [← evalGate_or_exists (layer8 q.bound?) x q N (by simp [layer8, hbN])
      (fun p => pBadFrame x b p) (fun p hp => by
          dsimp [layer8]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          by_cases hbp : 1 ≤ b ∧ b ≤ p
          · simp [evalL, hbp.1, hbp.2, hp]
          · have hlhs : evalL q 7 N x 0 b p 0 = false := by
              simp only [evalL]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega)]
            have hrhs : pBadFrame x b p = false := Bool.eq_false_iff.mpr fun h => by
              simp only [pBadFrame] at h
              split_ifs at h <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h <;> omega
            exact hlhs.trans hrhs.symm)]
    simp [evalL, pBadAtS, hbN]
  · rw [show evalL q 8 N x 0 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 (layer8 q.bound?) x q ?_
    simp [layer8, hbN]

private theorem evalL_8_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 8 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 8).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 8).2.wire N 2 b c d j.val)) := by
  rw [getLayer_8]
  by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N
  · rcases hcond with ⟨hb0, hbc, hcN⟩
    rw [← evalGate_and_forall (layer8 q.bound?) x q N
        (by simp [layer8, show 0 < b by omega, hbc, hcN])
        (fun s' => pBeatsOrNotFrame x s' b c) fun s' hs' => by
          dsimp [layer8]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp [evalL, hs', hb0, hbc, hcN]]
    simp [evalL, pAllSameLenBeats, hb0, hbc, hcN]
  · rw [show evalL q 8 N x 2 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 (layer8 q.bound?) x q ?_
    dsimp only [layer8, opOr, opNot, opAnd]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_8_a3_some_pos (B : ℕ) (q : MaxTCQuery) (hq : q.bound? = some B)
    {N b c d : ℕ} (x : BitString N) (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N)
    (hlen : c - b = 2 * (B.size + 1)) :
    evalL q 8 N x 3 b c d = Unbounded.extInterpretation majority ((layer8 (some B)).op N 3 b c d)
      (fun j => maxVal q N x ((layer8 (some B)).wire N 3 b c d j.val)) := by
  rw [← evalGate_and_forall (layer8 (some B)) x q B.size
      (by simp [layer8, show 0 < b by omega, hbc, hcN, hlen])
      (fun j => decide (xBit x (b + 3 + 2 * j) = B.testBit j)) fun j hj => by
        dsimp [layer8]
        have hlt : b + 3 + 2 * j < N := by omega
        by_cases hbit : B.testBit j = true <;>
          simp [hbit, maxVal_lt hlt, maxVal_negInput q x hlt]]
  simp [evalL, pEqB, hq, hb0, hbc, hcN, hlen]

private theorem evalL_8_a3_some (B : ℕ) (q : MaxTCQuery) (hq : q.bound? = some B)
    {N b c d : ℕ} (x : BitString N) :
    evalL q 8 N x 3 b c d = Unbounded.extInterpretation majority ((layer8 (some B)).op N 3 b c d)
      (fun j => maxVal q N x ((layer8 (some B)).wire N 3 b c d j.val)) := by
  by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N ∧ c - b = 2 * (B.size + 1)
  · exact evalL_8_a3_some_pos B q hq x hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2
  · have hlhs : evalL q 8 N x 3 b c d = false := by
      simp only [evalL]
      rw [hq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases h4 : 1 ≤ b ∧ b < c ∧ c < N
      · rw [ite_eq_left ⟨trivial, h4⟩]
        have hne : c - b ≠ 2 * (B.size + 1) := fun h => hcond ⟨h4.1, h4.2.1, h4.2.2, h⟩
        simp only [pEqB, h4.1, h4.2.1, h4.2.2, hne, and_false, decide_false, Bool.false_and]
      · rw [ite_eq_right (fun h => h4 h.2)]
    rw [hlhs]
    refine evalGate_or0 (layer8 (some B)) x q ?_
    dsimp only [layer8, opOr, opNot, opAnd]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs with hb hbc hcN hlen
    · exact absurd ⟨hb, hbc, hcN, hlen⟩ hcond
    · rfl
    · rfl
    · rfl
    · rfl

private theorem evalL_8_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 8 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 8).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 8).2.wire N 3 b c d j.val)) := by
  rw [getLayer_8]
  cases hq : q.bound? with
  | none =>
    have hlhs : evalL q 8 N x 3 b c d = false := by
      simp only [evalL]
      rw [hq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_self]
    rw [hlhs]
    refine evalGate_or0 (layer8 none) x q ?_
    simp [layer8]
  | some B => exact evalL_8_a3_some B q hq x

private theorem evalL_8_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 8 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 8).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 8).2.wire N 1 b c d j.val)) := by
  rw [getLayer_8]
  by_cases hbLe : b ≤ N
  · rw [← evalGate_not (layer8 q.bound?) x q (by simp [layer8, hbLe])]
    dsimp [layer8]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, hbLe]
  · rw [show evalL q 8 N x 1 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 (layer8 q.bound?) x q ?_
    dsimp only [layer8, opOr, opNot, opAnd]
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_8 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (hb : b < N + 4) :
    evalL q 8 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 8).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 8).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_8_a0 q x hb
  rcases eq_or_ne a 2 with rfl | h2
  · exact evalL_8_a2 q x
  rcases eq_or_ne a 3 with rfl | h3
  · exact evalL_8_a3 q x
  rcases eq_or_ne a 1 with rfl | h1
  · exact evalL_8_a1 q x
  rw [getLayer_8]
  rw [show evalL q 8 N x a b c d = false by
    simp only [evalL]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]]
  refine evalGate_or0 (layer8 q.bound?) x q ?_
  simp [layer8, h0, h1, h2, h3]

private theorem pLtBAt_iff_forall (B : ℕ) {N b c d : ℕ} (x : BitString N)
    (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N) (hlen : c - b = 2 * (B.size + 1))
    (hd : d < B.size) (hbit : B.testBit d = true) :
    pLtBAt B x b c d = decide (∀ j < B.size - d,
      (if j = 0 then !xBit x (b + 3 + 2 * d)
       else decide (xBit x (b + 3 + 2 * (d + j)) = B.testBit (d + j))) = true) := by
  rw [Bool.eq_iff_iff]
  simp only [pLtBAt, hb0, hbc, hcN, hlen, hd, hbit, and_self, decide_true, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨hx, hall⟩ j hj =>
      by split_ifs with h0 <;> [exact hx; exact decide_eq_true (hall j hj (by omega))],
    fun h => ⟨by simpa using h 0 (by omega),
      fun j hj1 hj2 => by simpa [show j ≠ 0 by omega] using h j hj1⟩⟩

private theorem evalL_9_a2_some_pos (B : ℕ) (q : MaxTCQuery) (hq : q.bound? = some B)
    {N b c d : ℕ} (x : BitString N) (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N)
    (hlen : c - b = 2 * (B.size + 1)) (hd : d < B.size) (hbit : B.testBit d = true) :
    evalL q 9 N x 2 b c d = Unbounded.extInterpretation majority ((layer9 (some B)).op N 2 b c d)
      (fun j => maxVal q N x ((layer9 (some B)).wire N 2 b c d j.val)) := by
  rw [← evalGate_and_forall (layer9 (some B)) x q (B.size - d)
      (by simp [layer9, show 0 < b by omega, hbc, hcN, hlen, hd, hbit])
      (fun j => if j = 0 then !xBit x (b + 3 + 2 * d)
        else decide (xBit x (b + 3 + 2 * (d + j)) = B.testBit (d + j)))
      fun j hj => by
        dsimp [layer9]
        simp only [decide_eq_true_eq]
        split_ifs with hj0 hbit'
        · exact maxVal_negInput q x (by omega)
        · have hlt : b + 3 + 2 * (d + j) < N := by omega
          simp [hbit', maxVal_lt hlt]
        · have hlt : b + 3 + 2 * (d + j) < N := by omega
          simp [hbit', maxVal_negInput q x hlt]]
  simpa [evalL, hq, hb0, hbc, hcN] using pLtBAt_iff_forall B x hb0 hbc hcN hlen hd hbit

private theorem evalL_9_a2_some (B : ℕ) (q : MaxTCQuery) (hq : q.bound? = some B)
    {N b c d : ℕ} (x : BitString N) :
    evalL q 9 N x 2 b c d = Unbounded.extInterpretation majority ((layer9 (some B)).op N 2 b c d)
      (fun j => maxVal q N x ((layer9 (some B)).wire N 2 b c d j.val)) := by
  by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N ∧ c - b = 2 * (B.size + 1) ∧
      d < B.size ∧ B.testBit d = true
  · exact evalL_9_a2_some_pos B q hq x hcond.1 hcond.2.1 hcond.2.2.1
      hcond.2.2.2.1 hcond.2.2.2.2.1 hcond.2.2.2.2.2
  · have hlhs : pLtBAt B x b c d = false := Bool.eq_false_iff.mpr fun ht => by
      simp only [pLtBAt, Bool.and_eq_true, decide_eq_true_eq] at ht
      exact hcond ht.1.1
    have hlhs' : evalL q 9 N x 2 b c d = false := by
      simp only [evalL]
      rw [hq]
      dsimp only
      rw [hlhs, ite_eq_right (by omega), ite_eq_right (by omega), ite_self]
    rw [hlhs']
    refine evalGate_or0 (layer9 (some B)) x q ?_
    dsimp only [layer9, opOr, opAnd]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs with hb hbc hcN hlen hd hbit <;>
      first | rfl | exact absurd ⟨hb, hbc, hcN, hlen, hd, hbit⟩ hcond

private theorem evalL_9_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 9 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 9).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 9).2.wire N 2 b c d j.val)) := by
  rw [getLayer_9]
  cases hq : q.bound? with
  | none =>
    have hlhs : evalL q 9 N x 2 b c d = false := by
      simp only [evalL]
      rw [hq, ite_eq_right (by omega), ite_eq_right (by omega), ite_self]
    rw [hlhs]
    refine evalGate_or0 (layer9 none) x q ?_
    simp [layer9]
  | some B => exact evalL_9_a2_some B q hq x

private theorem evalL_9_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 9 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 9).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 9).2.wire N 0 b c d j.val)) := by
  rw [getLayer_9, ← evalGate_or_exists (layer9 q.bound?) x q N (by simp [layer9])
      (fun s => pBadAtS x s) fun s hs => by
        dsimp [layer9]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp [evalL, hs]]
  simp [evalL, pAnyBad]

private theorem evalL_9_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 9 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 9).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 9).2.wire N 1 b c d j.val)) := by
  rw [getLayer_9]
  by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N
  · rcases hcond with ⟨hb0, hbc, hcN⟩
    rw [← evalGate_and3 (layer9 q.bound?) x q (by simp [layer9, show 0 < b by omega, hbc, hcN])]
    dsimp [layer9]
    repeat rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, pStrictMax, hb0, hbc, hcN, show c - b + 1 ≤ N by omega, Bool.and_assoc]
  · rw [show evalL q 9 N x 1 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
    refine evalGate_or0 (layer9 q.bound?) x q ?_
    dsimp only [layer9, opOr, opAnd]
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_9 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 9 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 9).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 9).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 2 with rfl | h2
  · exact evalL_9_a2 q x
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_9_a0 q x
  rcases eq_or_ne a 1 with rfl | h1
  · exact evalL_9_a1 q x
  rw [getLayer_9]
  rw [show evalL q 9 N x a b c d = false by
    simp only [evalL]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
  refine evalGate_or0 (layer9 q.bound?) x q ?_
  simp [layer9, h0, h1, h2]

private theorem evalL_10_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 10 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 10).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 10).2.wire N 2 b c d j.val)) := by
  rw [getLayer_10]
  by_cases hbN : b < N
  · rw [← evalGate_or_exists (layer10 q.bound?) x q N (by simp [layer10, hbN])
        (fun s => pStrictMax x s b) fun s hs => by
          dsimp [layer10]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          by_cases hsb : 1 ≤ s ∧ s < b
          · simp [evalL, hsb.1, hsb.2, hbN]
          · simp [evalL, pStrictMax, show ¬ (1 ≤ s ∧ s < b ∧ b < N) from fun h => hsb ⟨h.1, h.2.1⟩]]
    simp [evalL, pMaxTerm, hbN]
  · rw [show evalL q 10 N x 2 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 (layer10 q.bound?) x q ?_
    simp [layer10, hbN]

private theorem evalL_10_a3_eq (B : ℕ) (q : MaxTCQuery) (hq : q.bound? = some B)
    {N b c d : ℕ} (x : BitString N) (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N)
    (heq : c - b = 2 * (B.size + 1)) (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 10 N x 3 b c d = Unbounded.extInterpretation majority
      ((⟨10, layer10 (some B)⟩ : Σ l, GateLayer l).2.op N 3 b c d)
      (fun j => maxVal q N x
        ((⟨10, layer10 (some B)⟩ : Σ l, GateLayer l).2.wire N 3 b c d j.val)) := by
  rw [← evalGate_or_exists (layer10 (some B)) x q (B.size + 1)
      (by simp [layer10, show 0 < b by omega, hbc, hcN, heq])
      (fun j => if j = B.size then pEqB B x b c else pLtBAt B x b c j) fun j hj => by
        dsimp [layer10]
        simp only [decide_eq_true_eq]
        split_ifs <;> rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] <;>
          simp [evalL, hq, hb0, hbc, hcN]]
  have hlhs : evalL q 10 N x 3 b c d = pLeB B x b c := by
    simp only [evalL]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left ⟨trivial, hb0, hbc, hcN⟩, hq]
  rw [hlhs, Bool.eq_iff_iff]
  simp only [pLeB, hb0, hbc, hcN, heq, true_and, decide_true, Bool.true_and,
    lt_irrefl, decide_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨i, hi, hi'⟩)
    · exact ⟨B.size, by omega, by simpa using h⟩
    · exact ⟨i, by omega, by simpa [show i ≠ B.size by omega] using hi'⟩
  · rintro ⟨j, hj, hj'⟩
    by_cases h : j = B.size
    · exact Or.inl (by simpa [h] using hj')
    · exact Or.inr ⟨j, by omega, by simpa [h] using hj'⟩

private theorem evalL_10_a3_some_pos (B : ℕ) (q : MaxTCQuery) (hq : q.bound? = some B)
    {N b c d : ℕ} (x : BitString N) (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N)
    (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 10 N x 3 b c d = Unbounded.extInterpretation majority ((layer10 (some B)).op N 3 b c d)
      (fun j => maxVal q N x ((layer10 (some B)).wire N 3 b c d j.val)) := by
  by_cases hlt : c - b < 2 * (B.size + 1)
  · rw [← evalGate_and0 (layer10 (some B)) x q
        (by simp [layer10, show 0 < b by omega, hbc, hcN, hlt])]
    simp [evalL, hq, pLeB, hb0, hbc, hcN, hlt]
  by_cases heq : c - b = 2 * (B.size + 1)
  · simpa [hq] using evalL_10_a3_eq B q hq x hb0 hbc hcN heq hb hc
  · have hlhs : evalL q 10 N x 3 b c d = false := by
      simp only [evalL, pLeB]
      rw [hq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨trivial, hb0, hbc, hcN⟩]
      simp only [hlt, heq, decide_false, Bool.false_or, Bool.false_and, Bool.and_false]
    rw [hlhs]
    refine evalGate_or0 (layer10 (some B)) x q ?_
    dsimp only [layer10, opNot, opOr, opAnd]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_10_a3_some (B : ℕ) (q : MaxTCQuery) (hq : q.bound? = some B)
    {N b c d : ℕ} (x : BitString N) (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 10 N x 3 b c d = Unbounded.extInterpretation majority ((layer10 (some B)).op N 3 b c d)
      (fun j => maxVal q N x ((layer10 (some B)).wire N 3 b c d j.val)) := by
  by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N
  · exact evalL_10_a3_some_pos B q hq x hcond.1 hcond.2.1 hcond.2.2 hb hc
  · rw [show evalL q 10 N x 3 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 (layer10 (some B)) x q ?_
    dsimp only [layer10, opNot, opOr, opAnd]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_10_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N)
    (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 10 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 10).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 10).2.wire N 3 b c d j.val)) := by
  rw [getLayer_10]
  cases hq : q.bound? with
  | none =>
    have hlhs : evalL q 10 N x 3 b c d = false := by
      simp only [evalL]
      rw [hq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_self]
    rw [hlhs]
    refine evalGate_or0 (layer10 none) x q ?_
    simp [layer10]
  | some B => exact evalL_10_a3_some B q hq x hb hc

private theorem evalL_10_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) (hb : b < N + 4) :
    evalL q 10 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 10).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 10).2.wire N 1 b c d j.val)) := by
  rw [getLayer_10]
  by_cases hcond : 1 ≤ b ∧ b < N
  · rcases hcond with ⟨hb0, hbN⟩
    rw [← evalGate_or_exists (layer10 q.bound?) x q N
        (by simp [layer10, show 0 < b by omega, hbN]) (fun p => pStrictMax x b p) fun p hp => by
          dsimp [layer10]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          by_cases hbp : b < p
          · simp [evalL, hb0, hbp, hp]
          · simp [evalL, pStrictMax, show ¬ (1 ≤ b ∧ b < p ∧ p < N) from fun h => hbp h.2.1]]
    simp [evalL, pStrictMaxAtS, hb0, hbN]
  · rw [show evalL q 10 N x 1 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 (layer10 q.bound?) x q ?_
    dsimp only [layer10, opNot, opOr, opAnd]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_10_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 10 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 10).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 10).2.wire N 0 b c d j.val)) := by
  rw [getLayer_10, ← evalGate_not (layer10 q.bound?) x q (by simp [layer10])]
  dsimp [layer10]
  rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  simp [evalL]

private theorem evalL_10 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 10 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 10).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 10).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 1 with rfl | h1
  · exact evalL_10_a1 q x hb
  rcases eq_or_ne a 2 with rfl | h2
  · exact evalL_10_a2 q x
  rcases eq_or_ne a 3 with rfl | h3
  · exact evalL_10_a3 q x hb hc
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_10_a0 q x
  rw [getLayer_10]
  rw [show evalL q 10 N x a b c d = false by
    simp only [evalL]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]]
  refine evalGate_or0 (layer10 q.bound?) x q ?_
  simp [layer10, h0, h1, h2, h3]

private theorem evalL_11_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 11 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 11).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 11).2.wire N 0 b c d j.val)) := by
  rw [getLayer_11]
  rw [← evalGate_or_exists layer11 x q N (by simp [layer11]) (fun s => pStrictMaxAtS x s)
      (fun s hs => by
        dsimp [layer11]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        by_cases hs0 : 1 ≤ s
        · simp [evalL, hs0, hs]
        · simp [evalL, pStrictMaxAtS, show ¬ (1 ≤ s ∧ s < N) by omega])]
  simp [evalL, pUniqueMax]

private theorem evalL_11_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N)
    (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 11 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 11).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 11).2.wire N 1 b c d j.val)) := by
  rw [getLayer_11]
  by_cases h1c : 1 ≤ b ∧ b < c ∧ c < N
  · rw [← evalGate_not layer11 x q (by simp [layer11, show 0 < b by omega, h1c.2.1, h1c.2.2])]
    dsimp [layer11]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    cases hq : q.bound? <;> simp [evalL, hq, h1c.1, h1c.2.1, h1c.2.2]
  · rw [show evalL q 11 N x 1 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
    refine evalGate_or0 layer11 x q ?_
    dsimp only [layer11, opOr, opNot, opAnd]
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_11_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 11 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 11).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 11).2.wire N 2 b c d j.val)) := by
  rw [getLayer_11]
  by_cases h2c : b < N ∧ c < N
  · rw [← evalGate_and2 layer11 x q (by simp [layer11, h2c.1, h2c.2])]
    dsimp [layer11]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
      maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, pMaxTermCountEq, h2c.1, h2c.1.le, h2c.2]
  · rw [show evalL q 11 N x 2 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
    refine evalGate_or0 layer11 x q ?_
    dsimp only [layer11, opOr, opNot, opAnd]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_11 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 11 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 11).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 11).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_11_a0 q x
  rcases eq_or_ne a 1 with rfl | h1
  · exact evalL_11_a1 q x hb hc
  rcases eq_or_ne a 2 with rfl | h2
  · exact evalL_11_a2 q x
  rw [getLayer_11]
  rw [show evalL q 11 N x a b c d = false by
    simp only [evalL]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
  refine evalGate_or0 layer11 x q ?_
  simp [layer11, h0, h1, h2]

private theorem evalL_12_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 12 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 12).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 12).2.wire N 0 b c d j.val)) := by
  rw [getLayer_12, ← evalGate_and5 layer12 x q (by simp [layer12])]
  dsimp [layer12]
  rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
    maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
    maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
    maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  by_cases h0N : 0 < N
  · simp only [h0N, decide_true, ↓reduceIte]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, pValidCore, h0N, Bool.and_assoc]
  · simp [evalL, pValidCore, h0N, maxVal_constFalse]

private theorem evalL_12_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 12 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 12).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 12).2.wire N 2 b c d j.val)) := by
  rw [getLayer_12]
  by_cases hbN : b < N
  · rw [← evalGate_or_exists layer12 x q N (by simp [layer12, hbN])
      (fun p => pMaxTermCountEq x p b) (fun p hp => by
          dsimp [layer12]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp [evalL, hp, hbN])]
    simp [evalL, pIndicatorMaxHit, hbN]
  · rw [show evalL q 12 N x 2 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
    refine evalGate_or0 layer12 x q ?_
    simp [layer12, hbN]

private theorem evalL_12_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N)
    (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 12 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 12).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 12).2.wire N 1 b c d j.val)) := by
  rw [getLayer_12]
  by_cases h1c : 1 ≤ b ∧ b < c ∧ c < N
  · rw [← evalGate_and2 layer12 x q (by simp [layer12, show 0 < b by omega, h1c.2.1, h1c.2.2])]
    dsimp [layer12]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
      maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    cases hq : q.bound?
    · simp [evalL, hq, h1c.1, h1c.2.1, h1c.2.2]
    · simp [evalL, pBadFrameB, hq, h1c.1, h1c.2.1, h1c.2.2]
  · rw [show evalL q 12 N x 1 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
    refine evalGate_or0 layer12 x q ?_
    dsimp only [layer12, opAnd, opOr]
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_12 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 12 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 12).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 12).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_12_a0 q x
  rcases eq_or_ne a 2 with rfl | h2
  · exact evalL_12_a2 q x
  rcases eq_or_ne a 1 with rfl | h1
  · exact evalL_12_a1 q x hb hc
  rw [getLayer_12]
  rw [show evalL q 12 N x a b c d = false by
    simp only [evalL]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
  refine evalGate_or0 layer12 x q ?_
  simp [layer12, h0, h1, h2]

private theorem evalL_13_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) (hb : b < N + 4) :
    evalL q 13 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 13).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 13).2.wire N 0 b c d j.val)) := by
  rw [getLayer_13]
  by_cases hbN : b < N
  · rw [← evalGate_or_exists layer13 x q N (by simp [layer13, hbN])
      (fun p => match q.bound? with | some B => pBadFrameB B x b p | none => pIsFrame x b p)
      fun p hp => by
        dsimp [layer13]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        by_cases hbp : 1 ≤ b ∧ b < p
        · cases hq : q.bound? <;> simp [evalL, hq, hbp.1, hbp.2, hp]
        · cases hq : q.bound?
          · simp [evalL, pIsFrame,
              show ¬ (1 ≤ b ∧ b < p ∧ p < N) from fun h => hbp ⟨h.1, h.2.1⟩]
          · simp [evalL, pBadFrameB,
              show ¬ (1 ≤ b ∧ b < p ∧ p < N) from fun h => hbp ⟨h.1, h.2.1⟩]]
    cases hq : q.bound?
    · simp [evalL, hq, hbN]
    · simp [evalL, pBadBAtS, hq, hbN]
  · rw [show evalL q 13 N x 0 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 layer13 x q ?_
    simp [layer13, hbN]

private theorem evalL_13_a3_pos (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N)
    (hb2 : 2 * b + 1 < N) :
    evalL q 13 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 13).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 13).2.wire N 3 b c d j.val)) := by
  rw [getLayer_13, ← evalGate_and3 layer13 x q (by simp [layer13, hb2])]
  dsimp [layer13]
  rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
    maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  by_cases h17 : b % 17 = 7
  · simp only [h17, decide_true, ↓reduceIte]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, pIndicatorBitQ, hb2, show 2 * b < N by omega,
      show b / 17 + 1 ≤ N by omega, show b / 17 < N by omega, h17, Bool.and_assoc]
  · by_cases hdel : delimit2BitNat (b % 17) = 1
    · simp [evalL, pIndicatorBitQ, hb2, show 2 * b < N by omega,
        show b / 17 + 1 ≤ N by omega, h17, hdel, maxVal_constTrue]
    · simp [evalL, pIndicatorBitQ, hb2, show 2 * b < N by omega,
        show b / 17 + 1 ≤ N by omega, h17, hdel, maxVal_constFalse]

private theorem evalL_13_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 13 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 13).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 13).2.wire N 3 b c d j.val)) := by
  by_cases hb2 : 2 * b + 1 < N
  · exact evalL_13_a3_pos q x hb2
  · rw [getLayer_13]
    rw [show evalL q 13 N x 3 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 layer13 x q ?_
    simp [layer13, hb2]

private theorem evalL_13_a12 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (ha : a = 1 ∨ a = 2) :
    evalL q 13 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 13).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 13).2.wire N a b c d j.val)) := by
  rw [getLayer_13]
  by_cases hb2 : 2 * b + 1 < N
  · rcases ha with rfl | rfl
    · rw [← evalGate_and2 layer13 x q (by simp [layer13, hb2])]
      dsimp [layer13]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, pShapeQ, hb2, show 2 * b < N by omega, show b + 1 ≤ N by omega]
    · rw [← evalGate_and2 layer13 x q (by simp [layer13, hb2])]
      dsimp [layer13]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, pIndicatorLenQ, hb2, show 2 * b < N by omega, show b / 17 + 1 ≤ N by omega]
  · rcases ha with rfl | rfl <;>
      · rw [show evalL q 13 N x _ b c d = false by
          simp only [evalL]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]]
        refine evalGate_or0 layer13 x q ?_
        simp [layer13, hb2]

private theorem evalL_13 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) (hb : b < N + 4) :
    evalL q 13 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 13).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 13).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_13_a0 q x hb
  rcases eq_or_ne a 1 with rfl | h1
  · exact evalL_13_a12 q x (Or.inl rfl)
  rcases eq_or_ne a 2 with rfl | h2
  · exact evalL_13_a12 q x (Or.inr rfl)
  rcases eq_or_ne a 3 with rfl | h3
  · exact evalL_13_a3 q x
  rw [getLayer_13]
  rw [show evalL q 13 N x a b c d = false by
    simp only [evalL]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]]
  refine evalGate_or0 layer13 x q ?_
  simp [layer13, h0, h1, h2, h3]

private theorem evalL13_shape_eq (q : MaxTCQuery) {N j : ℕ} (x : BitString N) :
    evalL q 13 N x 1 j 0 0 = pShapeQ x j := by
  by_cases h : 2 * j + 1 < N <;> simp [evalL, h, pShapeQ]

private theorem evalL13_indicatorLen_eq (q : MaxTCQuery) {N j : ℕ} (x : BitString N) :
    evalL q 13 N x 2 j 0 0 = pIndicatorLenQ x j := by
  by_cases h : 2 * j + 1 < N <;> simp [evalL, h, pIndicatorLenQ]

private theorem evalL13_indicatorBit_eq (q : MaxTCQuery) {N j : ℕ} (x : BitString N) :
    evalL q 13 N x 3 j 0 0 = pIndicatorBitQ x j := by
  by_cases h : 2 * j + 1 < N <;> simp [evalL, h, pIndicatorBitQ]

private theorem evalL_14_wire2 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (hbc : b < c) (hcN : c < N)
    (_ha : a < 2 * (b - (2 * a + 1)) + 3 * d + 2 * (c - b + 1) + 3) :
    maxVal q N x (layer14.wire N a b c d 2) =
      let off := a - (2 * (b - (2 * a + 1)) + 3 * d)
      if off < 2 * (c - b + 1) then (if off % 2 = 1 then xBit x (b + off / 2) else true)
      else if off < 2 * (c - b + 1) + 2 then true else false := by
  dsimp [layer14]
  simp only [decide_eq_true_eq]
  split_ifs with h1 h2 h3
  · exact maxVal_lt (by omega)
  · exact maxVal_constTrue q x
  · exact maxVal_constTrue q x
  · exact maxVal_constFalse q x

private theorem evalL_14_pos (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (hb : b < N + 4) (hc : c < N + 4) (hab : 2 * a + 1 ≤ b) (hbc : b < c) (hcN : c < N)
    (hdN : d < N) (hlo : 2 * (b - (2 * a + 1)) + 3 * d ≤ a)
    (hhi : a < 2 * (b - (2 * a + 1)) + 3 * d + 2 * (c - b + 1) + 3) :
    evalL q 14 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 14).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 14).2.wire N a b c d j.val)) := by
  rw [getLayer_14, ← evalGate_and3 layer14 x q
      (by simp [layer14, hbc, hcN, hdN, hlo, hhi, show 2 * a < b by omega])]
  rw [evalL_14_wire2 q x hbc hcN hhi]
  dsimp [layer14]
  rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
    maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  simp [evalL, pBoundedBitCell, hab, hbc, hcN, hdN, hlo, hhi,
    show 1 ≤ b by omega, (hbc.trans hcN).le, Bool.and_assoc]

private theorem evalL_14 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (hb : b < N + 4) (hc : c < N + 4) :
    evalL q 14 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 14).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 14).2.wire N a b c d j.val)) := by
  by_cases hcond : 2 * a + 1 ≤ b ∧ b < c ∧ c < N ∧ d < N ∧
      2 * (b - (2 * a + 1)) + 3 * d ≤ a ∧
      a < 2 * (b - (2 * a + 1)) + 3 * d + 2 * (c - b + 1) + 3
  · exact evalL_14_pos q x hb hc hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
      hcond.2.2.2.2.1 hcond.2.2.2.2.2
  · rw [getLayer_14]
    simp only [evalL, pBoundedBitCell, decide_eq_false hcond, Bool.false_and]
    refine evalGate_or0 layer14 x q ?_
    dsimp only [layer14, opAnd, opOr]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_15_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 15 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 15).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 15).2.wire N 0 b c d j.val)) := by
  rw [getLayer_15]
  rw [← evalGate_or_exists layer15 x q N (by simp [layer15])
      (fun j => match q.bound? with
        | some B => pBadBAtS B x j | none => decide (∃ p < N, pIsFrame x j p = true))
      (fun j hj => by
        dsimp [layer15]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        cases hq : q.bound? <;> simp [evalL, hq, hj])]
  cases hq : q.bound?
  · simp [evalL, hq]
  · simp [evalL, pAnyBadB, hq]

private theorem evalL_15 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 15 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 15).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 15).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_15_a0 q x
  rw [getLayer_15]
  by_cases ha4 : a < 4
  · rw [← evalGate_or_exists layer15 x q N (by simp [layer15, ha4])
        (fun k => if a = 1 then pShapeQ x k
          else if a = 2 then pIndicatorLenQ x k else pIndicatorBitQ x k)
        fun k hk => by
          rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl
          · dsimp [layer15]
            rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
            simp [evalL13_shape_eq]
          · dsimp [layer15]
            rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
            simp [evalL13_indicatorLen_eq]
          · dsimp [layer15]
            rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
            simp [evalL13_indicatorBit_eq]]
    rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl <;> simp [evalL]
  · rw [show evalL q 15 N x a b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    refine evalGate_or0 layer15 x q ?_
    simp [layer15, ha4]

private theorem evalL_16_a2_rhs (q : MaxTCQuery) {N b : ℕ} (x : BitString N)
    (_hb2 : 2 * b + 1 < N) :
    maxVal q N x (let pref := 2 * (N - (2 * b + 1))
      if decide (b < pref) then constTrueW N
      else if decide ((b - pref) / 3 + 1 < N + 1) then wire4 N 3 3 N ((b - pref) / 3 + 1) 0
      else constFalseW N) =
      decide (b < 2 * (N - (2 * b + 1)) + 3 * ∑ j ∈ Finset.range N, (pIsTerm x j).toNat) := by
  have hS : ∑ j ∈ Finset.range N, (pIsTerm x j).toNat ≤ N :=
    (Finset.sum_le_sum fun _ _ => Bool.toNat_le _).trans (by simp)
  by_cases hbp : b < 2 * (N - (2 * b + 1))
  · simp [hbp, maxVal_constTrue,
      show b < 2 * (N - (2 * b + 1)) + 3 * ∑ j ∈ Finset.range N, (pIsTerm x j).toNat by omega]
  by_cases hle : (b - 2 * (N - (2 * b + 1))) / 3 + 1 ≤ N
  · simp only [hbp, Nat.lt_succ_of_le hle, decide_false, Bool.false_eq_true,
      decide_true, ↓reduceIte]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    have h3 : evalL q 3 N x 3 N ((b - 2 * (N - (2 * b + 1))) / 3 + 1) 0 =
        pCountGe x N ((b - 2 * (N - (2 * b + 1))) / 3 + 1) := by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨trivial, le_rfl, hle⟩]
    rw [h3, Bool.eq_iff_iff]
    simp only [pCountGe, le_rfl, hle, and_self, decide_true, Bool.true_and, decide_eq_true_eq]
    omega
  · simp [hbp, show ¬ (b - 2 * (N - (2 * b + 1))) / 3 + 1 < N + 1 by omega, maxVal_constFalse,
      show ¬ b < 2 * (N - (2 * b + 1)) + 3 * ∑ j ∈ Finset.range N, (pIsTerm x j).toNat by omega]

private theorem evalL_16_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 16 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 16).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 16).2.wire N 2 b c d j.val)) := by
  rw [getLayer_16]
  by_cases hb2 : 2 * b + 1 < N
  · rw [← evalGate_and2 layer16 x q (by simp [layer16, hb2])]
    dsimp [layer16]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega), evalL_16_a2_rhs q x hb2]
    simp [evalL, pBoundedLenQ, hb2, show 2 * b < N by omega]
  · rw [show evalL q 16 N x 2 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
    refine evalGate_or0 layer16 x q ?_
    simp [layer16, hb2]

private theorem evalL_16_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N)
    (hb : b < N + 4) (hc : c < N + 4) (hd : d < N + 4) :
    evalL q 16 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 16).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 16).2.wire N 1 b c d j.val)) := by
  rw [getLayer_16]
  by_cases hcond : b < N ∧ c < N ∧ d < N
  · rcases hcond with ⟨hbN, hcN, hdN⟩
    rw [← evalGate_or_exists layer16 x q N (by simp [layer16, hbN, hcN, hdN])
        (fun t => pBoundedBitCell x b c d t) fun t ht => by
          dsimp [layer16]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp [evalL]]
    simp [evalL, hbN, hcN, hdN]
  · rw [show evalL q 16 N x 1 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
    refine evalGate_or0 layer16 x q ?_
    dsimp only [layer16, opNot, opOr, opAnd]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_16 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (hb : b < N + 4) (hc : c < N + 4) (hd : d < N + 4) :
    evalL q 16 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 16).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 16).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 1 with rfl | h1
  · exact evalL_16_a1 q x hb hc hd
  rcases eq_or_ne a 2 with rfl | h2
  · exact evalL_16_a2 q x
  rw [getLayer_16]
  rcases eq_or_ne a 0 with rfl | h0
  · rw [← evalGate_not layer16 x q (by simp [layer16])]
    dsimp [layer16]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    cases hq : q.bound? <;> simp [evalL, hq]
  rw [show evalL q 16 N x a b c d = false by
    simp only [evalL]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
  refine evalGate_or0 layer16 x q ?_
  simp [layer16, h0, h1, h2]

private theorem evalL_17_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 17 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 17).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 17).2.wire N 1 b c d j.val)) := by
  rw [getLayer_17]
  by_cases hcond : b < N ∧ c < N
  · rcases hcond with ⟨hbN, hcN⟩
    rw [← evalGate_or_exists layer17 x q N (by simp [layer17, hbN, hcN])
        (fun p => decide (∃ t < N, pBoundedBitCell x b c p t = true)) fun p hp => by
          dsimp [layer17]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp [evalL, hbN, hcN, hp]]
    simp [evalL, hbN, hcN]
  · rw [show evalL q 17 N x 1 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
    refine evalGate_or0 layer17 x q ?_
    dsimp only [layer17, opAnd, opOr]
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_17_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 17 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 17).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 17).2.wire N 2 b c d j.val)) := by
  rw [getLayer_17]
  rw [← evalGate_or_exists layer17 x q N (by simp [layer17]) (fun k => pBoundedLenQ x k)
      (fun k hk => by
        dsimp [layer17]
        simp only [decide_eq_true_eq]
        split_ifs with hk2
        · rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp [evalL, hk2]
        · simp [pBoundedLenQ, hk2, maxVal_constFalse])]
  simp [evalL]

private theorem evalL_17 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 17 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 17).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 17).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 1 with rfl | h1
  · exact evalL_17_a1 q x
  rcases eq_or_ne a 2 with rfl | h2
  · exact evalL_17_a2 q x
  rw [getLayer_17]
  rcases eq_or_ne a 0 with rfl | h0
  · rw [← evalGate_and2 layer17 x q (by simp [layer17])]
    dsimp [layer17]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
      maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    cases q.bound? <;> simp [evalL]
  rw [show evalL q 17 N x a b c d = false by
    simp only [evalL]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]]
  refine evalGate_or0 layer17 x q ?_
  simp [layer17, h0, h1, h2]

private theorem evalL_18_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 18 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 18).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 18).2.wire N 0 b c d j.val)) := by
  rw [getLayer_18]
  by_cases hbN : b < N
  · rw [← evalGate_or_exists layer18 x q N (by simp [layer18, hbN])
        (fun s => decide (∃ p < N, decide (∃ t < N, pBoundedBitCell x b s p t = true) = true))
        fun s hs => by
          dsimp [layer18]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp [evalL, hbN, hs]]
    simp [evalL, hbN]
  · rw [show evalL q 18 N x 0 b c d = false by
      simp only [evalL]
      rw [ite_eq_right (by omega)]]
    refine evalGate_or0 layer18 x q ?_
    simp [layer18, hbN]

private theorem evalL_18 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 18 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 18).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 18).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_18_a0 q x
  rw [getLayer_18]
  rw [show evalL q 18 N x a b c d = false by
    simp only [evalL]
    rw [ite_eq_right (by omega)]]
  refine evalGate_or0 layer18 x q ?_
  simp [layer18, h0]

private theorem evalL_19 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 19 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 19).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 19).2.wire N a b c d j.val)) := by
  rw [getLayer_19]
  rcases eq_or_ne a 0 with rfl | h0
  · by_cases hb2 : 2 * b + 1 < N
    · rw [← evalGate_and2 layer19 x q (by simp [layer19, hb2])]
      dsimp [layer19]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, hb2, show 2 * b < N by omega, show b < N by omega]
    · rw [show evalL q 19 N x 0 b c d = false by
        simp only [evalL]
        rw [ite_eq_right (by omega)]]
      refine evalGate_or0 layer19 x q ?_
      simp [layer19, hb2]
  rw [show evalL q 19 N x a b c d = false by
    simp only [evalL]
    rw [ite_eq_right (by omega)]]
  refine evalGate_or0 layer19 x q ?_
  simp [layer19, h0]

private theorem evalL_20 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 20 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 20).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 20).2.wire N a b c d j.val)) := by
  rw [getLayer_20]
  rcases eq_or_ne a 0 with rfl | h0
  · rw [← evalGate_or_exists layer20 x q N (by simp [layer20]) (fun k => evalL q 19 N x 0 k 0 0)
        (fun k hk => by
          dsimp [layer20]
          simp only [decide_eq_true_eq]
          split_ifs with hk2
          · exact maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)
          · simp [evalL, hk2, maxVal_constFalse])]
    rw [Bool.eq_iff_iff]
    simp only [evalL, ↓reduceIte, decide_eq_true_eq]
    refine exists_congr fun k => and_congr_right fun _ => ?_
    by_cases hk2 : 2 * k + 1 < N
    · simp [hk2, Bool.and_eq_true]
    · simp [hk2]
  rw [show evalL q 20 N x a b c d = false by
    simp only [evalL]
    rw [ite_eq_right (by omega)]]
  refine evalGate_or0 layer20 x q ?_
  simp [layer20, h0]

private theorem evalL_21_pay (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    maxVal q N x ((layer21 q).wire N 0 b c d 1) = match q with
      | .shape | .shapeB _ => decide (∃ k < N, pShapeQ x k = true)
      | .indicatorLen => decide (∃ k < N, pIndicatorLenQ x k = true)
      | .indicatorBit => decide (∃ k < N, pIndicatorBitQ x k = true)
      | .boundedLen _ => decide (∃ k < N, pBoundedLenQ x k = true)
      | .boundedBit _ => decide (∃ k < N, 2 * k + 1 < N ∧ pFirstFalse x (2 * k) = true ∧
          decide (∃ s < N, decide (∃ p < N,
            decide (∃ t < N, pBoundedBitCell x k s p t = true) = true) = true) = true) := by
  cases q <;> dsimp [layer21] <;>
    rw [maxVal_wire4 _ x (by omega) (by omega) (by omega) (by omega)] <;> simp [evalL]

private theorem evalL_21 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 21 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 21).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 21).2.wire N a b c d j.val)) := by
  rw [getLayer_21]
  rcases eq_or_ne a 0 with rfl | h0
  · rw [← evalGate_and2 (layer21 q) x q (by simp [layer21])]
    rw [evalL_21_pay q x]
    cases q <;>
      · dsimp [layer21, MaxTCQuery.bound?]
        rw [maxVal_wire4 _ x (by omega) (by omega) (by omega) (by omega)]
        simp [evalL, MaxTCQuery.bound?]
  rw [show evalL q 21 N x a b c d = false by
    simp only [evalL]
    rw [ite_eq_right (by omega)]]
  refine evalGate_or0 (layer21 q) x q ?_
  simp [layer21, h0]

private theorem maxTC_hval_gate (q : MaxTCQuery) (N : ℕ) (x : BitString N)
    (g : Fin ((maxTC q).numG N)) :
    maxVal q N x (N + g.val) = Unbounded.extInterpretation majority ((maxTC q).op N g.val)
      (fun j => maxVal q N x ((maxTC q).wireAt N g.val j.val)) := by
  have hl : layerIdx g.val N < 22 := (Nat.div_lt_iff_lt_mul (stride4_pos N)).mpr
    (by simpa [maxTC, Nat.mul_comm] using g.isLt)
  obtain ⟨ha, hb, hc, hd⟩ := coord_lt g.val N
  have hval_lhs : maxVal q N x (N + g.val) = evalL q (layerIdx g.val N) N x
      (coordA g.val N) (coordB g.val N) (coordC g.val N) (coordD g.val N) := by simp [maxVal]
  rw [hval_lhs]
  dsimp [maxTC, maxTCOp, maxTCWireAt]
  rcases hl_eq : layerIdx g.val N with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | l
  · exact evalL_0 q x
  · exact evalL_1 q x
  · exact evalL_2 q x
  · exact evalL_3 q x
  · exact evalL_4 q x hb hc
  · exact evalL_5 q x
  · exact evalL_6 q x hb hc
  · exact evalL_7 q x
  · exact evalL_8 q x hb
  · exact evalL_9 q x
  · exact evalL_10 q x hb hc
  · exact evalL_11 q x hb hc
  · exact evalL_12 q x hb hc
  · exact evalL_13 q x hb
  · exact evalL_14 q x hb hc
  · exact evalL_15 q x
  · exact evalL_16 q x hb hc hd
  · exact evalL_17 q x
  · exact evalL_18 q x
  · exact evalL_19 q x
  · exact evalL_20 q x
  · exact evalL_21 q x
  · omega

/-! ### Part 5c: Circuit semantics vs. `MaxInstance` and `BoundedMaxInstance` -/

private theorem xBit_eq_uBit_drop {N k : ℕ} (x : BitString N) (_h2k : 2 * k + 1 < N)
    (hx2k : xBit x (2 * k) = false) (j : ℕ) (hj : 2 * k ≤ j) (hjN : j < N) :
    xBit x j = uBit ((List.ofFn x).drop (2 * k + 1)) (j - 2 * k) := by
  by_cases hjk : j = 2 * k
  · subst hjk; simp [uBit, hx2k]
  · simp [uBit, show j - 2 * k ≠ 0 by omega, List.getD_eq_getElem?_getD, List.getElem?_drop,
      show 2 * k + 1 + (j - 2 * k - 1) = j by omega, xBit, hjN]

private theorem pFirstFalse_unique {N a b : ℕ} (x : BitString N)
    (ha : pFirstFalse x a = true) (hb : pFirstFalse x b = true) : a = b := by
  simp only [pFirstFalse, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Bool.noConfusion ((hb.2 a hlt).symm.trans ha.1.2)
  · exact Bool.noConfusion ((ha.2 b hgt).symm.trans hb.1.2)

private theorem pIsTerm_iff_isTerm1 {N k : ℕ} (x : BitString N) (h2k : 2 * k + 1 < N)
    (hff : pFirstFalse x (2 * k) = true) :
    let u := (List.ofFn x).drop (2 * k + 1)
    (∀ p ≤ 2 * k, pIsTerm x p = false) ∧
      (∀ p, 2 * k < p → p < N → (pIsTerm x p = true ↔ IsTerm1 u (p - 2 * k))) := by
  have hff' := hff
  simp only [pFirstFalse, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hff'
  rcases hff' with ⟨⟨_, hx2k⟩, hones⟩
  let u := (List.ofFn x).drop (2 * k + 1)
  have hx_uBit := xBit_eq_uBit_drop x h2k hx2k
  refine ⟨fun p hp => ?_, fun p hp2k hpN => ?_⟩
  · simp only [pIsTerm, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_exists, not_and]
    by_cases hpN : p < N
    · right; intro q hq hsp
      simp only [pTermSpan, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsp
      exact Bool.noConfusion ((hones q (by omega)).symm.trans hsp.1.1.2)
    · exact Or.inl hpN
  · simp only [pIsTerm, hpN, decide_true, Bool.true_and, decide_eq_true_eq, pTermSpan,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · rintro ⟨q, hqp, ⟨⟨⟨hqp', _, hpar⟩, hxq⟩, hxp⟩, hbtw⟩
      have hq2k : 2 * k ≤ q := by
        by_contra hlt; exact Bool.noConfusion ((hones q (by omega)).symm.trans hxq)
      refine ⟨by omega, by
        simp only [List.length_drop, List.length_ofFn]
        omega, by rwa [← hx_uBit p hp2k.le hpN], q - 2 * k,
        by omega, by rwa [← hx_uBit q hq2k (hqp.trans hpN)], fun r hr1 hr2 => ?_, by omega⟩
      simpa [hx_uBit (2 * k + r) (by omega) (by omega)] using hbtw (2 * k + r) (by omega) (by omega)
    · rintro ⟨_, _, hup, q', hq'p, huq', hbtw, hpar⟩
      refine ⟨2 * k + q', by omega, ⟨⟨⟨by omega, trivial, by omega⟩, ?_⟩, ?_⟩,
        fun r hr1 hr2 => ?_⟩
      · rwa [hx_uBit (2 * k + q') (by omega) (by omega), Nat.add_sub_cancel_left]
      · rwa [hx_uBit p hp2k.le hpN]
      · simpa [hx_uBit r (by omega) (hr1.trans hpN)] using hbtw (r - 2 * k) (by omega) (by omega)

private theorem pIsFrame_iff_frame1 {N k : ℕ} (x : BitString N) (h2k : 2 * k + 1 < N)
    (hff : pFirstFalse x (2 * k) = true) :
    let u := (List.ofFn x).drop (2 * k + 1)
    ∀ s p, pIsFrame x s p = true ↔
      2 * k + 1 ≤ s ∧ s < p ∧ p < N ∧
        (s - 2 * k = 1 ∨ IsTerm1 u (s - 2 * k - 1)) ∧ IsTerm1 u (p - 2 * k) ∧
        ∀ r', s - 2 * k ≤ r' → r' < p - 2 * k → ¬ IsTerm1 u r' := by
  obtain ⟨hlow, hshift⟩ := pIsTerm_iff_isTerm1 x h2k hff
  let u := (List.ofFn x).drop (2 * k + 1)
  dsimp only
  intro s p
  simp only [pIsFrame, pIsStart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨hs0, hsp, hpN⟩, hs1, hstart⟩, htp⟩, hnone⟩
    have hs2k : 2 * k + 1 ≤ s := by
      rcases hstart with hsff | hst
      · have := pFirstFalse_unique x hsff hff; omega
      · by_contra hlt; exact Bool.noConfusion ((hlow (s - 1) (by omega)).symm.trans hst)
    have hst1 : s - 2 * k = 1 ∨ IsTerm1 u (s - 2 * k - 1) := by
      rcases hstart with hsff | hst
      · left; have := pFirstFalse_unique x hsff hff; omega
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
      · left; rw [show s - 1 = 2 * k by omega]; exact hff
      · right; have := ht.1; exact (hshift (s - 1) (by omega) (by omega)).mpr
          (by simpa [show s - 1 - 2 * k = s - 2 * k - 1 by omega] using ht)
    refine ⟨⟨⟨⟨by omega, hsp, hpN⟩, ⟨by omega, hsp.trans hpN⟩, hs_start⟩,
      (hshift p (by omega) hpN).mpr htp⟩, fun r hsr hrp => ?_⟩
    exact Bool.eq_false_iff.mpr fun htr =>
      hnone (r - 2 * k) (by omega) (by omega) ((hshift r (by omega) (hrp.trans hpN)).mp htr)

private theorem isTerm1_encIntList_iff (entries : List ℤ) (hent : entries ≠ [])
    (hpos : ∀ z ∈ entries, 0 < z) :
    ∀ p, IsTerm1 (encIntList entries) p ↔
      ∃ t : Fin entries.length,
        p = ∑ j ∈ Finset.range (t.val + 1),
          (delimit (encIntBin (entries.getD j 0))).length := by
  induction entries with
  | nil => exact absurd rfl hent
  | cons z rest ih =>
    intro p
    rw [encIntList, encList_cons, isTerm1_delimit_append (by simp [encIntBin])]
    cases rest with
    | nil =>
      have hno : ∀ q, ¬ IsTerm1 [] q := fun q h => by
        have := h.1; have := h.2.1; simp at *; omega
      simp [hno]
    | cons z2 rest2 =>
      have ih' := ih (List.cons_ne_nil _ _) (fun v hv => hpos v (List.mem_cons_of_mem _ hv))
      refine ⟨fun h => ?_, ?_⟩
      · rcases h with rfl | ⟨hlt, hr⟩
        · exact ⟨0, by simp⟩
        · obtain ⟨t, ht⟩ := (ih' _).mp hr
          refine ⟨t.succ, ?_⟩
          rw [Fin.val_succ, Finset.sum_range_succ']
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          omega
      · rintro ⟨t, rfl⟩
        cases t using Fin.cases with
        | zero => exact Or.inl (by simp)
        | succ t =>
          have hdz : 0 < (delimit (encIntBin z)).length := by enc_len
          have hfirst : 0 < ∑ j ∈ Finset.range (t.val + 1),
              (delimit (encIntBin ((z2 :: rest2).getD j 0))).length :=
            Nat.lt_of_lt_of_le (by enc_len)
              (Finset.single_le_sum (f := fun j =>
                  (delimit (encIntBin ((z2 :: rest2).getD j 0))).length)
                (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos _)))
          rw [Fin.val_succ, Finset.sum_range_succ']
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          exact Or.inr ⟨by omega, (ih' _).mpr ⟨t, by rw [Nat.add_sub_cancel]⟩⟩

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

private theorem encIntList_length_pos (entries : List ℤ) (hent : entries ≠ []) :
    0 < (encIntList entries).length :=
  Nat.lt_of_lt_of_le (List.length_pos_of_ne_nil hent) (length_le_length_encList encIntBin entries)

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
    (hit' : ∀ q, IsTerm1 (encIntList entries) q ↔
      ∃ t : Fin entries.length, q = end1 entries t.val)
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
    rw [hcons, BinarySub.bits_getD, nat_testBit_size_sub_one hnat]
  · intro i hi
    have hb := xBit_encProd_slice x entries hx t (3 + 2 * i) (by omega)
    simp only [delimit_eq_ofFn_bits, List.getElem_ofFn, Fin.val_cast, length_encIntBin,
      show 3 + 2 * i ≠ 2 * (entries[t.val].natAbs.size + 1) by omega, ↓reduceIte,
      show (3 + 2 * i) % 2 ≠ 0 by omega,
      show (3 + 2 * i) / 2 = i + 1 by omega] at hb
    have hcons : (encIntBin entries[t.val]).getD (i + 1) false =
        entries[t.val].natAbs.testBit i := by
      simp only [encIntBin_apply, List.getD_cons_succ]
      exact BinarySub.bits_getD _ _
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
  refine ⟨hlen, hff, hvp,
    fun m => ⟨fun hm => pFirstFalse_unique x hm hff, fun h => h ▸ hff⟩⟩

private theorem pIsTerm_of_encProd_iff {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) :
    ∀ j < N, pIsTerm x j = true ↔
      ∃ t : Fin entries.length, j = 2 * k + end1 entries t.val := by
  obtain ⟨h2k, hff, _, _⟩ :=
    pFirstFalse_of_encProd x (encIntList entries) (encIntList_length_pos entries hent) hx
  obtain ⟨_, _, _, hdrop⟩ :=
    (ofFn_eq_encProd_encUnary_encBits_iff x k (encIntList entries)).mp hx
  obtain ⟨hlow, hshift⟩ := pIsTerm_iff_isTerm1 x h2k hff
  intro j hjN
  by_cases hj : 2 * k < j
  · rw [hshift j hj hjN, ← hdrop, isTerm1_encIntList_iff entries hent hpos]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, by simp only [end1, frameLen] at ht ⊢; omega⟩,
      fun ⟨t, hjt⟩ => ⟨t, by simp only [end1, frameLen, hjt, Nat.add_sub_cancel_left]⟩⟩
  · refine ⟨fun h => absurd h (by simp [hlow j (by omega)]), fun ⟨t, hjt⟩ => ?_⟩
    have := (frameLen_pos_val _ (hpos _ (List.getElem_mem t.isLt))).2
    have h0 : 0 < end1 entries t.val := by
      rw [end1, Finset.sum_range_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem t.isLt, Option.getD_some]
      omega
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
  obtain ⟨h2k, hff, _, _⟩ :=
    pFirstFalse_of_encProd x (encIntList entries) (encIntList_length_pos entries hent) hx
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
    obtain ⟨t, ht1, ht2⟩ :=
      (isFrame1_encIntList_iff entries hent hpos (s - 2 * k) (p - 2 * k)).mp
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
  exact ⟨fun ⟨i, h1, h2, h3⟩ =>
      ⟨i.val, i.isLt, h1, h2, fun j hj1 hj2 => h3 ⟨j, hj2⟩ hj1⟩,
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
    ∃ t : Fin entries.length,
      s = 2 * k + start1 entries t.val ∧ p = 2 * k + end1 entries t.val ∧
      ∀ u : Fin entries.length, u ≠ t → entries[u.val] < entries[t.val] := by
  simp only [pStrictMax, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsm
  rcases hsm with ⟨⟨⟨_, hf⟩, hnl⟩, hall⟩
  obtain ⟨t, rfl, rfl⟩ := (pIsFrame_of_encProd_iff x entries hent hpos hx s p).mp hf
  have hxt := xBit_of_encProd_encIntList x entries hx t (hpos _ (List.getElem_mem t.isLt))
  have hlen : ∀ u : Fin entries.length,
      entries[u.val].natAbs.size ≤ entries[t.val].natAbs.size := fun u => by
    by_contra hgt
    exact Bool.noConfusion (hnl.symm.trans ((pLenGe_of_encProd_iff x entries hent hpos hx
      (2 * k + end1 entries t.val - (2 * k + start1 entries t.val) + 1)).mpr ⟨u, by omega⟩))
  refine ⟨t, rfl, rfl, fun u hut => ?_⟩
  have hpu := hpos _ (List.getElem_mem u.isLt)
  have hpt := hpos _ (List.getElem_mem t.isLt)
  rcases Nat.lt_or_eq_of_le (hlen u) with hsz_lt | hsz_eq
  · have := natAbs_lt_of_size_lt hsz_lt; omega
  · have hxu := xBit_of_encProd_encIntList x entries hx u hpu
    have hfp0 := (pIsFrame_of_encProd_iff x entries hent hpos hx _ _).mpr ⟨u, rfl, rfl⟩
    have hfp := hfp0
    simp only [pIsFrame, Bool.and_eq_true, decide_eq_true_eq] at hfp
    simp only [pAllSameLenBeats, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hb := hall.2 (2 * k + start1 entries u.val) (by have := hfp.1.1.1; omega)
    have hne_s : 2 * k + start1 entries u.val ≠ 2 * k + start1 entries t.val := fun heq =>
      hut (start1_inj entries hpos (by omega))
    simp only [pBeatsOrNotFrame, hne_s, show 2 * k + start1 entries u.val ≠ 0 by omega,
      decide_false, Bool.false_or,
      show 2 * k + start1 entries u.val +
        (2 * k + end1 entries t.val - (2 * k + start1 entries t.val)) =
        2 * k + end1 entries u.val by omega,
      hfp.1.1.1.2.2, ↓reduceIte, hfp0, Bool.not_true, Bool.and_eq_true, decide_eq_true_eq,
      pSameLenBeats, pWinsAt, Bool.not_eq_true'] at hb
    rcases hb.2.2 with ⟨δ, hδ, h3δ, hpar, ⟨⟨_, hx1⟩, hx2⟩, hrest⟩
    have hlt_abs : entries[u.val].natAbs < entries[t.val].natAbs := by
      refine (natAbs_lt_iff_msb hsz_eq).mpr ⟨(δ - 3) / 2, by omega, ?_, ?_, fun j _ hj2 => ?_⟩
      · have hidx : 2 * k + start1 entries u.val + 3 + 2 * ((δ - 3) / 2) =
            2 * k + start1 entries u.val + δ := by omega
        exact (hxu.2.2.2 _ (by omega)).symm.trans (hidx ▸ hx1)
      · have hidx : 2 * k + start1 entries t.val + 3 + 2 * ((δ - 3) / 2) =
            2 * k + start1 entries t.val + δ := by omega
        exact (hxt.2.2.2 _ (by omega)).symm.trans (hidx ▸ hx2)
      · have hr' := hrest (3 + 2 * j) (by omega) (by omega) (by omega)
        have hidx1 : 2 * k + start1 entries u.val + (3 + 2 * j) =
            2 * k + start1 entries u.val + 3 + 2 * j := by omega
        have hidx2 : 2 * k + start1 entries t.val + (3 + 2 * j) =
            2 * k + start1 entries t.val + 3 + 2 * j := by omega
        rw [hidx1, hidx2] at hr'
        exact (hxu.2.2.2 j (by omega)).symm.trans (hr'.trans (hxt.2.2.2 j hj2))
    omega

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
              by simpa [← Nat.add_assoc, hxt.2.2.2 i hi] using hb_t⟩,
              fun δ' hd1 hd2 hp' => ?_⟩⟩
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
    (hux : ∀ j, 2 * k ≤ j → j < N →
      xBit x j = uBit ((List.ofFn x).drop (2 * k + 1)) (j - 2 * k)) :
    let u := (List.ofFn x).drop (2 * k + 1)
    ∀ s' p', s' ≤ p' → (s' = 1 ∨ IsTerm1 u (s' - 1)) → IsTerm1 u p' →
      (∀ r', s' ≤ r' → r' < p' → ¬ IsTerm1 u r') →
      s' + 4 ≤ p' ∧ uBit u (s' + 1) = false ∧ uBit u (p' - 1) = true := by
  obtain ⟨_, hshift⟩ := pIsTerm_iff_isTerm1 x h2k hff
  intro u s' p' hs'p' hs' hp' hnone
  have hu_len : u.length = N - (2 * k + 1) := by simp [u]
  have hs1 : 1 ≤ s' := hs'.elim (fun h => h ▸ le_rfl) fun h => by have := h.1; omega
  have hp_len : p' ≤ u.length := hp'.2.1
  have hne : s' ≠ p' := by
    intro hsp_eq; subst hsp_eq
    have hst : pIsStart x (2 * k + s') = true := by
      simp only [pIsStart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨⟨by omega, by omega⟩, hs'.elim
        (fun h => Or.inl (by rw [show 2 * k + s' - 1 = 2 * k by omega]; exact hff))
        fun h => Or.inr (by
          have := h.1
          have hsub : 2 * k + s' - 1 - 2 * k = s' - 1 := by omega
          exact (hshift (2 * k + s' - 1) (by omega) (by omega)).mpr (hsub ▸ h))⟩
    have hpt : pIsTerm x (2 * k + s') = true :=
      (hshift (2 * k + s') (by omega) (by omega)).mpr (by simpa using hp')
    have hltN : 2 * k + s' < N := by omega
    exact not_pBadFrame_of_pAnyBad_false hnobad (by omega) hltN
      (by simp [pBadFrame, show 1 ≤ 2 * k + s' by omega, hltN, hst, hpt])
  have hfr := (pIsFrame_iff_frame1 x h2k hff (2 * k + s') (2 * k + p')).mpr
    ⟨by omega, by omega, by omega, by simpa using hs', by simpa using hp',
      fun r' hr1 hr2 => hnone r' (by simpa using hr1) (by simpa using hr2)⟩
  have hnb : pGoodData x (2 * k + s') (2 * k + p') = true := by
    by_contra hng
    exact not_pBadFrame_of_pAnyBad_false (s := 2 * k + s') (p := 2 * k + p')
      hnobad (by omega) (by omega) (by
        rw [pBadFrame, ite_eq_right (by omega)]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        exact ⟨⟨⟨by omega, by omega, by omega⟩, hfr⟩, Bool.eq_false_iff.mpr hng⟩)
  simp only [pGoodData, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hnb
  refine ⟨by omega, ?_, ?_⟩
  · simpa [show 2 * k + s' + 1 - 2 * k = s' + 1 by omega] using
      (hux (2 * k + s' + 1) (by omega) (by omega)).symm.trans hnb.1.2
  · simpa [show 2 * k + p' - 1 - 2 * k = p' - 1 by omega] using
      (hux (2 * k + p' - 1) (by omega) (by omega)).symm.trans hnb.2

private theorem pValidCore_parse {N k : ℕ} (x : BitString N) (h2k : 2 * k + 1 < N)
    (hff : pFirstFalse x (2 * k) = true) (hterm_end : pIsTerm x (N - 1) = true)
    (hnobad : pAnyBad x = false) :
    ∃ entries : List ℤ, entries ≠ [] ∧ (∀ z ∈ entries, 0 < z) ∧
      List.ofFn x = encProd encUnary encIntList (k, entries) := by
  let u := (List.ofFn x).drop (2 * k + 1)
  have hff' := hff
  simp only [pFirstFalse, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hff'
  have hx_eq : List.ofFn x = encProd encUnary encBits (k, u) :=
    (ofFn_eq_encProd_encUnary_encBits_iff x k u).mpr
      ⟨by omega, fun r hr => by simpa [xBit, r.isLt] using hff'.2 r.val hr,
       by simpa [xBit, show 2 * k < N by omega] using hff'.1.2, rfl⟩
  have hend : IsTerm1 u u.length := by
    simpa [u, show N - 1 - 2 * k = N - (2 * k + 1) by omega] using
      ((pIsTerm_iff_isTerm1 x h2k hff).2 (N - 1) (by omega) (by omega)).mp hterm_end
  obtain ⟨entries, hent, hpos, hu_eq⟩ := parse_encIntList_of_isTerm1 u.length u rfl
    (List.ne_nil_of_length_pos (by simp [u]; omega)) hend
    (pValidCore_parse_good x h2k hff hnobad (xBit_eq_uBit_drop x h2k hff'.1.2))
  exact ⟨entries, hent, hpos, by simpa [encProd_apply, hu_eq] using hx_eq⟩

/-- Soundness of the core circuit validity predicate `pValidCore`: any accepted bit-string
decodes to a valid `encProd encUnary encMaxInstance (k, a)` query. -/
private theorem pValidCore_mp {N : ℕ} (x : BitString N) (hv : pValidCore x = true) :
    ∃ (a : MaxInstance) (k : ℕ), List.ofFn x = encProd encUnary encMaxInstance (k, a) := by
  simp only [pValidCore, pValidPrefix, pTwoOrMore, pAnyBad, pUniqueMax, pStrictMaxAtS,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv
  rcases hv with
    ⟨⟨⟨⟨⟨k, hkN, h2k, hff⟩, hN0, hterm_end⟩, j0, hj0, hterm_j0⟩, hnobad⟩,
      s0, hs0, _, p0, _, hsm⟩
  obtain ⟨entries, hent, hpos, hx_int⟩ :=
    pValidCore_parse x h2k hff hterm_end hnobad
  obtain ⟨t0, ht0⟩ :=
    (pIsTerm_of_encProd_iff x entries hent hpos hx_int j0 (by omega)).mp hterm_j0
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
  exact ⟨⟨entries, h2len, fun i => hpos _ (List.getElem_mem i.isLt), tmax, hstrict⟩,
    k, hx_int⟩

private theorem pAnyBad_eq_false_of_encProd {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) :
    pAnyBad x = false := by
  have hit := pIsTerm_of_encProd_iff x entries hent hpos hx
  have hpf := pIsFrame_of_encProd_iff x entries hent hpos hx
  have hlen_pos := encIntList_length_pos entries hent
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
  have hlen_pos := encIntList_length_pos a.entries hent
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
      refine ⟨⟨d, hd⟩,
        by simpa [fa, ← Nat.add_assoc, hxb.2.2.2 d (by omega)] using hfd, hdb,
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
        decide_eq_false
          (show ¬ 2 * (a.entries[t.val].natAbs.size + 1) < 2 * (B.size + 1) by omega),
        decide_eq_false
          (show ¬ 2 * (a.entries[t.val].natAbs.size + 1) = 2 * (B.size + 1) by omega),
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

private theorem shape_eval_aux {N : ℕ} (x : BitString N) (a : MaxInstance) (k : ℕ)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a)) :
    decide (∃ j < N, pShapeQ x j = true) = true ↔ k < a.entries.length := by
  have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
  have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by have := a.two_le_length; omega)
  have hpos := a.entries_pos
  have hlen_pos := encIntList_length_pos a.entries hent
  obtain ⟨h2k, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries) hlen_pos hx'
  have hsum := (sum_pIsTerm_eq x a.entries hent hpos hx').1
  simp only [pShapeQ, pCountGe, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, _, ⟨⟨_, hff⟩, _, hge⟩⟩
    obtain rfl : j = k := by have := (hff_eq (2 * j)).mp hff; omega
    omega
  · intro hk
    exact ⟨k, by omega,
      ⟨⟨h2k, (hff_eq (2 * k)).mpr rfl⟩, ⟨le_rfl, by omega⟩, by omega⟩⟩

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
    exact ⟨⟨a, (pAnyBadB_of_encProd_iff B x a hx).mp hb⟩,
      k, hx, (shape_eval_aux x a k hx).mp hsh⟩
  · rintro ⟨a, k, hx, hk⟩
    have hx' : List.ofFn x = encProd encUnary encMaxInstance (k, a.toMaxInstance) := hx
    exact ⟨⟨pValidCore_mpr x a.toMaxInstance k hx',
      (pAnyBadB_of_encProd_iff B x a.toMaxInstance hx').mpr a.le_bound⟩,
      (shape_eval_aux x a.toMaxInstance k hx').mpr hk⟩

private theorem encRat_two_three_len {q : ℚ} (hq : q = 2 ∨ q = 3) : (encRat q).length = 8 := by
  rcases hq with rfl | rfl
  · have hlen := congrArg List.length delimit_encRat_two
    rw [length_delimit] at hlen; simp only [List.length_cons, List.length_nil] at hlen; omega
  · have hlen := congrArg List.length delimit_encRat_three
    rw [length_delimit] at hlen; simp only [List.length_cons, List.length_nil] at hlen; omega

private theorem encRatList_indicator_length (a : MaxInstance) :
    (encRatList (List.ofFn (maxIndicatorParams a))).length = 17 * a.entries.length := by
  have hlen := length_encList_of_forall encRat (List.ofFn (maxIndicatorParams a))
    (k := 8) fun q hq => by
    simp only [List.mem_ofFn, maxIndicatorParams] at hq
    obtain ⟨i, rfl⟩ := hq
    apply encRat_two_three_len; by_cases h : i = a.maxIdx <;> simp [h]
  simpa [encRatList, Nat.mul_comm] using hlen

private theorem delimit_encRat_bit (isThree : Bool) (r : ℕ) (hr : r < 17) :
    (delimit (encRat (if isThree then 3 else 2)))[r]'(by
        cases isThree
        · change r < (delimit (encRat 2)).length
          rw [delimit_encRat_two]
          exact hr
        · change r < (delimit (encRat 3)).length
          rw [delimit_encRat_three]
          exact hr) =
      (if r = 7 then isThree else decide (delimit2BitNat r = 1)) := by
  let tbl : List Bool :=
    [true, true, true, false, true, true, true, isThree,
     true, true, true, true, true, false, true, true, false]
  have hdel : delimit (encRat (if isThree then 3 else 2)) = tbl := by
    cases isThree
    · exact delimit_encRat_two
    · exact delimit_encRat_three
  have ht : ∀ i : Fin 17, tbl[i.val] =
      (if i.val = 7 then isThree else decide (delimit2BitNat i.val = 1)) := by
    intro i; cases isThree <;> fin_cases i <;> rfl
  have hd := congrArg (fun l : List Bool => l[r]?) hdel
  rw [List.getElem?_eq_getElem (hdel ▸ hr), List.getElem?_eq_getElem (by simpa [tbl] using hr),
    Option.some.injEq] at hd
  exact hd.trans (ht ⟨r, hr⟩)

private theorem encRatList_indicator_getElem?_iff (a : MaxInstance) (k : ℕ) :
    (encRatList (List.ofFn (maxIndicatorParams a)))[k]? = some true ↔
      k / 17 < a.entries.length ∧
        if k % 17 = 7 then k / 17 = a.maxIdx.val else delimit2BitNat (k % 17) = 1 := by
  have hget := getElem?_encList_of_forall encRat (List.ofFn (maxIndicatorParams a)) (k := 8)
    (fun q hq => by
      simp only [List.mem_ofFn, maxIndicatorParams] at hq
      obtain ⟨i, rfl⟩ := hq
      apply encRat_two_three_len
      by_cases h : i = a.maxIdx <;> simp [h]) k
  simp only [show 2 * 8 + 1 = 17 by omega] at hget
  rw [hget]
  by_cases hlt : k / 17 < a.entries.length
  · rw [List.getElem?_ofFn, dite_eq_left (by simpa using hlt), Option.bind_some]
    have hr : k % 17 < 17 := Nat.mod_lt _ (by omega)
    let is3 := decide ((⟨k / 17, hlt⟩ : Fin a.entries.length) = a.maxIdx)
    have hq : maxIndicatorParams a ⟨k / 17, hlt⟩ = if is3 then 3 else 2 := by
      simp [maxIndicatorParams, is3]
    rw [hq, List.getElem?_eq_getElem (by
        cases is3
        · change k % 17 < (delimit (encRat 2)).length
          rw [delimit_encRat_two]
          exact hr
        · change k % 17 < (delimit (encRat 3)).length
          rw [delimit_encRat_three]
          exact hr),
      Option.some.injEq, delimit_encRat_bit is3 _ hr]
    split_ifs with h7
    · simp [is3, Fin.ext_iff, hlt]
    · simp only [decide_eq_true_eq, hlt, true_and]
  · simp [hlt]

private theorem indicatorMaxHit_iff {N : ℕ} (x : BitString N) (a : MaxInstance) (k : ℕ)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a))
    (t : ℕ) (ht : t < a.entries.length) :
    pIndicatorMaxHit x t = true ↔ t = a.maxIdx.val := by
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
  simp only [pIndicatorMaxHit, pMaxTermCountEq, pMaxTerm, pCountEq, Bool.and_eq_true,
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
    have ht_lt : a.maxIdx.val < N := Nat.lt_of_lt_of_le a.maxIdx.isLt
      (by
        have hl : a.entries.length ≤ (encIntList a.entries).length :=
          length_le_length_encList encIntBin a.entries
        omega)
    have hsm' := hsm
    simp only [pStrictMax, pIsFrame, Bool.and_eq_true, decide_eq_true_eq] at hsm'
    refine ⟨ht_lt, 2 * k + end1 a.entries a.maxIdx.val, he_lt a.maxIdx,
      ⟨⟨⟨he_lt a.maxIdx, ht_lt⟩, he_lt a.maxIdx,
        2 * k + start1 a.entries a.maxIdx.val, by omega,
        hsm⟩, ⟨(he_lt a.maxIdx).le, ht_lt⟩, (hsum a.maxIdx).symm⟩⟩

private theorem indicatorLen_eval {N : ℕ} (x : BitString N) :
    evalL .indicatorLen 21 N x 0 0 0 0 = true ↔
      ∃ (a : MaxInstance) (k : ℕ), List.ofFn x = encBitQuery encMaxInstance (k, a) ∧
        k < (encRatList (List.ofFn (maxIndicatorParams a))).length := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte, Bool.and_eq_true]
  constructor
  · rintro ⟨hv, hrl⟩
    obtain ⟨a, k, hx⟩ := pValidCore_mp x hv
    have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by have := a.two_le_length; omega)
    obtain ⟨_, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries)
      (encIntList_length_pos a.entries hent) hx
    have hsum := (sum_pIsTerm_eq x a.entries hent a.entries_pos hx).1
    simp only [decide_eq_true_eq, pIndicatorLenQ, pCountGe, Bool.and_eq_true] at hrl
    rcases hrl with ⟨j, _, ⟨_, hff⟩, _, hge⟩
    have hjk : j = k := by have := (hff_eq (2 * j)).mp hff; omega
    subst j; rw [hsum] at hge
    exact ⟨a, k, hx, by rw [encRatList_indicator_length]; omega⟩
  · rintro ⟨a, k, hx, hk⟩
    rw [encRatList_indicator_length] at hk
    have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by have := a.two_le_length; omega)
    obtain ⟨h2k, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries)
      (encIntList_length_pos a.entries hent) hx
    have hsum := (sum_pIsTerm_eq x a.entries hent a.entries_pos hx).1
    refine ⟨pValidCore_mpr x a k hx, ?_⟩
    simp only [decide_eq_true_eq, pIndicatorLenQ, pCountGe, Bool.and_eq_true]
    exact ⟨k, by omega, ⟨h2k, (hff_eq (2 * k)).mpr rfl⟩, ⟨le_rfl, by omega⟩, by omega⟩

private theorem indicatorBit_eval {N : ℕ} (x : BitString N) :
    evalL .indicatorBit 21 N x 0 0 0 0 = true ↔
      ∃ (a : MaxInstance) (k : ℕ), List.ofFn x = encBitQuery encMaxInstance (k, a) ∧
        (encRatList (List.ofFn (maxIndicatorParams a)))[k]? = some true := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte, Bool.and_eq_true]
  constructor
  · rintro ⟨hv, hrb⟩
    obtain ⟨a, k, hx⟩ := pValidCore_mp x hv
    have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by have := a.two_le_length; omega)
    have hsum := (sum_pIsTerm_eq x a.entries hent a.entries_pos hx).1
    obtain ⟨_, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries)
      (encIntList_length_pos a.entries hent) hx
    simp only [decide_eq_true_eq, pIndicatorBitQ, pCountGe, Bool.and_eq_true] at hrb
    rcases hrb with ⟨j, _, ⟨⟨⟨_, hff⟩, _, hge⟩, hbit⟩⟩
    have hjk : j = k := by have := (hff_eq (2 * j)).mp hff; omega
    subst j
    have hkt : k / 17 < a.entries.length := by omega
    refine ⟨a, k, hx, (encRatList_indicator_getElem?_iff a k).mpr ⟨hkt, ?_⟩⟩
    split_ifs with h7
    · exact (indicatorMaxHit_iff x a k hx (k / 17) hkt).mp (by simpa [h7] using hbit)
    · simpa [h7] using hbit
  · rintro ⟨a, k, hx, hb⟩
    rw [encRatList_indicator_getElem?_iff] at hb
    rcases hb with ⟨hkt, hbit⟩
    have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by have := a.two_le_length; omega)
    obtain ⟨h2k, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries)
      (encIntList_length_pos a.entries hent) hx
    have hsum := (sum_pIsTerm_eq x a.entries hent a.entries_pos hx).1
    refine ⟨pValidCore_mpr x a k hx, ?_⟩
    simp only [decide_eq_true_eq, pIndicatorBitQ, pCountGe, Bool.and_eq_true]
    refine ⟨k, by omega,
      ⟨⟨⟨h2k, (hff_eq (2 * k)).mpr rfl⟩, ⟨le_rfl, by omega⟩, by omega⟩, ?_⟩⟩
    split_ifs with h7
    · simpa [h7] using (indicatorMaxHit_iff x a k hx (k / 17) hkt).mpr (by simpa [h7] using hbit)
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

/-- Characterization of `pBoundedBitCell x k s p t` on an encoded `MaxInstance` when `u` is the
frame containing index `k`. -/
private theorem boundedBit_cell_eq {N k : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encProd encUnary encIntList (k, a.entries)) (u : Fin a.entries.length)
    (hlo : ratStart a.entries u.val ≤ k) (hhi : k < ratEnd a.entries u.val) :
    pBoundedBitCell x k (2 * k + start1 a.entries u.val)
        (2 * k + end1 a.entries u.val) u.val = true ↔
      (encRatList (List.ofFn (maxParams a)))[k]? = some true := by
  have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by have := a.two_le_length; omega)
  have hpos := a.entries_pos
  have hN_eq := length_ofFn_encProd_encUnary encIntList x a.entries hx
  have hfr := (pIsFrame_of_encProd_iff x a.entries hent hpos hx _ _).mpr ⟨u, rfl, rfl⟩
  have hfr' := hfr
  simp only [pIsFrame, Bool.and_eq_true, decide_eq_true_eq] at hfr'
  rcases hfr'.1.1.1 with ⟨_, hsp, hpN⟩
  have hfl := (frameLen_pos_val _ (hpos _ (List.getElem_mem u.isLt))).1
  have hxb := xBit_of_encProd_encIntList x a.entries hx u (a.pos u)
  have hre : ratEnd a.entries u.val = ratStart a.entries u.val + ratFrameLen a.entries[u.val] := by
    simp [ratEnd, ratStart, Finset.sum_range_succ, List.getD_eq_getElem?_getD, u.isLt]
  have hr_st : 2 * (2 * k + start1 a.entries u.val - (2 * k + 1)) + 3 * u.val =
      ratStart a.entries u.val := by
    rw [ratStart_eq_start1]; omega
  let off := k - ratStart a.entries u.val
  have hoff_lt : off < ratFrameLen a.entries[u.val] := by omega
  have hslice := encRatList_maxParams_getElem?_slice a.entries u off hoff_lt
  rw [show ratStart a.entries u.val + off = k by omega] at hslice
  have hu_ltN : u.val < N := Nat.lt_of_lt_of_le u.isLt
    (by
      have hl : a.entries.length ≤ (encIntList a.entries).length :=
        length_le_length_encList encIntBin a.entries
      omega)
  have hcnt : pCountEq x (2 * k + start1 a.entries u.val) u.val = true := by
    simp [pCountEq, show 2 * k + start1 a.entries u.val ≤ N by omega, hu_ltN,
      sum_pIsTerm_start1 x a.entries hent hpos hx u]
  rw [encRatList_maxParams_eq_map, hslice, Option.some.injEq,
    boundedBit_delimit_bit x a hx u off hoff_lt]
  have hst2k : 2 * k + 1 ≤ 2 * k + start1 a.entries u.val := by
    dsimp [start1]
    omega
  have hfl_eq : 2 * k + end1 a.entries u.val - (2 * k + start1 a.entries u.val) + 1 =
      frameLen a.entries[u.val] := by omega
  have hk_hi : k < ratStart a.entries u.val + 2 * frameLen a.entries[u.val] + 3 := by
    simp only [ratFrameLen] at hoff_lt
    omega
  simp only [pBoundedBitCell, hst2k, hsp, hpN, hu_ltN, hr_st, hlo, hfl_eq, hk_hi, hfr, hcnt,
    and_self, decide_true, Bool.true_and]
  rfl

/-- Soundness of the cell-extraction predicate `pBoundedBitCell` for bounded `MAX`
parameters. -/
private theorem boundedBit_cell_mp {N k : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a))
    (h : ∃ s < N, ∃ p < N, ∃ t < N, pBoundedBitCell x k s p t = true) :
    (encRatList (List.ofFn (maxParams a)))[k]? = some true := by
  have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
  have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by have := a.two_le_length; omega)
  rcases h with ⟨s, _, p, _, t, _, hcell⟩
  have hcell' := hcell
  simp only [pBoundedBitCell, Bool.and_eq_true, decide_eq_true_eq] at hcell
  rcases hcell with ⟨⟨⟨⟨_, _, _, _, hoff_lo, hoff_hi⟩, hfr⟩, hcnt⟩, htail⟩
  obtain ⟨u, rfl, rfl⟩ :=
    (pIsFrame_of_encProd_iff x a.entries hent a.entries_pos hx' s p).mp hfr
  simp only [pCountEq, Bool.and_eq_true, decide_eq_true_eq] at hcnt
  obtain rfl : t = u.val := by
    rw [sum_pIsTerm_start1 x a.entries hent a.entries_pos hx' u] at hcnt
    exact hcnt.2
  have hxb := xBit_of_encProd_encIntList x a.entries hx' u (a.pos u)
  have hfl : frameLen a.entries[u.val] = 2 * (a.entries[u.val].natAbs.size + 1) + 1 :=
    (frameLen_pos_val _ (a.pos u)).1
  have hr_st := ratStart_eq_start1 a.entries u.val
  have hst1 : 1 ≤ start1 a.entries u.val := by
    dsimp [start1]
    omega
  have hre : ratEnd a.entries u.val = ratStart a.entries u.val + ratFrameLen a.entries[u.val] := by
    simp [ratEnd, ratStart, Finset.sum_range_succ, List.getD_eq_getElem?_getD, u.isLt]
  have hhi : k < ratEnd a.entries u.val := by
    rw [hre]
    simp only [ratFrameLen]
    by_contra hge
    rw [hr_st] at hge
    have h1 : ¬ (k - (2 * (2 * k + start1 a.entries u.val - (2 * k + 1)) + 3 * u.val) <
        2 * (2 * k + end1 a.entries u.val - (2 * k + start1 a.entries u.val) + 1)) := by omega
    have h2 : ¬ (k - (2 * (2 * k + start1 a.entries u.val - (2 * k + 1)) + 3 * u.val) <
        2 * (2 * k + end1 a.entries u.val - (2 * k + start1 a.entries u.val) + 1) + 2) := by omega
    simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at htail
  exact (boundedBit_cell_eq x a hx' u (by omega) hhi).mp hcell'

/-- Completeness of `pBoundedBitCell`: any true output bit of `maxParams a` is witnessed by a
matching `(s, p, t)` frame cell. -/
private theorem boundedBit_cell_mpr {N k : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a))
    (hk_some : (encRatList (List.ofFn (maxParams a)))[k]? = some true) :
    ∃ s < N, ∃ p < N, ∃ t < N, pBoundedBitCell x k s p t = true := by
  have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
  have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by have := a.two_le_length; omega)
  have hk_lt : k < (encRatList (a.entries.map fun z : ℤ => (z : ℚ))).length := by
    rw [← encRatList_maxParams_eq_map]; by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk_some; exact absurd hk_some (by simp)
  obtain ⟨u, hlo, hhi⟩ := ratStart_find_interval a.entries hent k hk_lt
  have hN_eq := length_ofFn_encProd_encUnary encIntList x a.entries hx'
  have hfr := (pIsFrame_of_encProd_iff x a.entries hent a.entries_pos hx' _ _).mpr ⟨u, rfl, rfl⟩
  simp only [pIsFrame, Bool.and_eq_true, decide_eq_true_eq] at hfr
  have hu_ltN : u.val < N := Nat.lt_of_lt_of_le u.isLt
    (by
      have hl : a.entries.length ≤ (encIntList a.entries).length :=
        length_le_length_encList encIntBin a.entries
      omega)
  exact ⟨2 * k + start1 a.entries u.val, by omega, 2 * k + end1 a.entries u.val,
    hfr.1.1.1.2.2, u.val, hu_ltN, (boundedBit_cell_eq x a hx' u hlo hhi).mpr hk_some⟩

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
    have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by have := a.two_le_length; omega)
    obtain ⟨_, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries)
      (encIntList_length_pos a.entries hent) hx
    have hsum := (sum_pIsTerm_eq x a.entries hent a.entries_pos hx).1
    have hN_eq := length_ofFn_encProd_encUnary encIntList x a.entries hx
    simp only [decide_eq_true_eq, pBoundedLenQ, Bool.and_eq_true] at hbl
    rcases hbl with ⟨j, _, ⟨_, hff⟩, hlt⟩
    have hjk : j = k := by have := (hff_eq (2 * j)).mp hff; omega
    subst j; rw [hsum] at hlt
    exact ⟨⟨a, hba⟩, k, hx, by
      rw [encRatList_maxParams_length]
      have hl : a.entries.length ≤ (encIntList a.entries).length :=
        length_le_length_encList encIntBin a.entries
      dsimp only
      omega⟩
  · rintro ⟨a, k, hx, hk⟩
    have hent : a.entries ≠ [] := List.ne_nil_of_length_pos (by have := a.two_le_length; omega)
    obtain ⟨h2k, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries)
      (encIntList_length_pos a.entries hent) hx
    have hsum := (sum_pIsTerm_eq x a.entries hent a.toMaxInstance.entries_pos hx).1
    have hN_eq := length_ofFn_encProd_encUnary encIntList x a.entries hx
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
    have hlen_pos := encIntList_length_pos a.entries
      (List.ne_nil_of_length_pos (by have := a.two_le_length; omega))
    obtain ⟨_, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries) hlen_pos hx
    simp only [decide_eq_true_eq] at hbit
    rcases hbit with ⟨j, _, _, hff, s, hs, p, hp, t, ht, hcell⟩
    have hjk : j = k := by have := (hff_eq (2 * j)).mp hff; omega
    subst j
    exact ⟨⟨a, hba⟩, k, hx, boundedBit_cell_mp x a hx ⟨s, hs, p, hp, t, ht, hcell⟩⟩
  · rintro ⟨a, k, hx, hbit⟩
    have hlen_pos := encIntList_length_pos a.entries
      (List.ne_nil_of_length_pos (by have := a.two_le_length; omega))
    obtain ⟨h2k, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries) hlen_pos hx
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

private def invRatBit (m r : ℕ) : Bool :=
  if r = 2 * m.size + 10 then false
  else if r % 2 = 0 then true
  else if r / 2 = 0 ∨ r / 2 = 2 ∨ r / 2 = 3 then true
  else if r / 2 < 5 then false
  else m.testBit (r / 2 - 5)

private theorem delimit_encRat_inv_bit (m : ℕ) (hm : 0 < m) (r : ℕ)
    (hr : r < 2 * m.size + 11) :
    (delimit (encRat ((m : ℚ)⁻¹)))[r]'(by rw [length_delimit, encRat_inv_length m hm]; omega) =
      invRatBit m r := by
  have hd := congrArg (fun l : List Bool => l[r]?)
    (delimit_eq_ofFn_bits (w := encRat ((m : ℚ)⁻¹)))
  rw [List.getElem?_eq_getElem (by rw [length_delimit, encRat_inv_length m hm]; omega),
    List.getElem?_eq_getElem (by simp only [List.length_ofFn, encRat_inv_length m hm]; omega),
    Option.some.injEq] at hd
  have hlen_inv : ([true, false, true, true, false] ++ m.bits).length = 5 + m.size := by
    rw [← encRat_inv_eq m hm]; exact encRat_inv_length m hm
  rw [hd]
  simp only [List.getElem_ofFn, Fin.val_cast, encRat_inv_eq m hm, hlen_inv, invRatBit,
    show 2 * (5 + m.size) = 2 * m.size + 10 by omega]
  by_cases h1 : r = 2 * m.size + 10
  · simp [h1]
  by_cases h2 : r % 2 = 0
  · simp [h1, h2]
  simp only [h1, h2, ↓reduceIte]
  rcases r / 2 with _ | _ | _ | _ | _ | u <;> try rfl
  rw [show u + 1 + 1 + 1 + 1 + 1 = 5 + u by omega, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp),
    show ([true, false, true, true, false] : List Bool).length = 5 from rfl,
    Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD, BinarySub.bits_getD]
  simp [show ¬ (5 + u = 2) by omega, show ¬ (5 + u = 3) by omega]

private theorem encRatList_inv_getElem?_iff (m : ℕ) (hm : 0 < m) (k : ℕ) :
    (encRatList (List.ofFn fun _ : Fin m => ((m : ℚ))⁻¹))[k]? = some true ↔
      k < m * (2 * m.size + 11) ∧ invRatBit m (k % (2 * m.size + 11)) = true := by
  have hget := getElem?_encList_of_forall encRat (List.ofFn fun _ : Fin m => ((m : ℚ))⁻¹)
    (k := 5 + m.size) (fun q hq => by
      simp only [List.mem_ofFn] at hq; obtain ⟨_, rfl⟩ := hq; exact encRat_inv_length m hm) k
  simp only [show 2 * (5 + m.size) + 1 = 2 * m.size + 11 by omega] at hget
  rw [hget]
  by_cases hlt : k / (2 * m.size + 11) < m
  · have hk_lt : k < m * (2 * m.size + 11) := (Nat.div_lt_iff_lt_mul (by omega)).mp hlt
    rw [List.getElem?_ofFn, dite_eq_left (by simpa using hlt), Option.bind_some,
      List.getElem?_eq_getElem (by rw [length_delimit, encRat_inv_length m hm]
                                   exact (Nat.mod_lt k (by omega)).trans_eq (by omega)),
      Option.some.injEq,
      delimit_encRat_inv_bit m hm (k % (2 * m.size + 11)) (Nat.mod_lt k (by omega))]
    simp [hk_lt]
  · have hk_ge : ¬ k < m * (2 * m.size + 11) :=
      fun h => hlt ((Nat.div_lt_iff_lt_mul (by omega)).mpr h)
    simp [hlt, hk_ge]

/-! ### Part 6: Uniformity theorems (`NC¹` shape/params and `NC` init via `L ⊆ NL ⊆ NC²`) -/

private theorem mem_TC0_of_maxTC (q : MaxTCQuery) (L : Language Bool)
    (hout : ∀ (N : ℕ) (x : BitString N), evalL q 21 N x 0 0 0 0 = true ↔ List.ofFn x ∈ L) :
    L ∈ LogspaceUniformTC 0 :=
  (maxTC q).mem_logspaceUniformTC_zero L (maxVal q) (fun _ x i => by simp [maxVal, i.isLt])
    (maxTC_hval_gate q) fun N x => by
      dsimp [maxTC]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      exact hout N x

private theorem shape_uniform_of_tc {α : Type} (enc : α ↪ List Bool) (q : MaxTCQuery)
    (len : α → ℕ) (hle : ∀ a, len a ≤ (enc a).length)
    (heval : ∀ (N : ℕ) (x : BitString N), evalL q 21 N x 0 0 0 0 = true ↔
      ∃ (a : α) (k : ℕ), List.ofFn x = encBitQuery enc (k, a) ∧ k < len a) :
    BitComputableIn nc1Discipline.paramClass enc encUnary len := by
  refine ⟨⟨fun L => L, by fun_prop, fun a => by simpa [encUnary_apply] using hle a⟩, ?_, ?_⟩
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one (mem_TC0_of_maxTC q _ fun N x => ?_)
    rw [heval N x]
    simp only [outputBitLanguage, encUnary_apply]
    refine exists_congr fun a => exists_congr fun k => and_congr_right fun _ =>
      ⟨fun hk => by simp [hk], fun hk => by by_cases hlt : k < len a <;> simp_all⟩
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one (mem_TC0_of_maxTC q _ fun N x => ?_)
    rw [heval N x]
    simp only [outputLenLanguage, encUnary_apply, List.length_replicate]
    rfl

/-- Uniform `NC¹` extraction of the input dimension `a.entries.length` for arbitrary-bit-width
`MaxInstance`. -/
theorem maxShape_uniform :
    BitComputableIn nc1Discipline.paramClass encMaxInstance encUnary
      (fun a => a.entries.length) :=
  shape_uniform_of_tc encMaxInstance .shape (fun a => a.entries.length)
    (fun a => length_le_length_encList encIntBin a.entries) fun _ x => shape_eval x

/-- Uniform `NC¹` extraction of the input dimension `a.entries.length` for bounded-entry
`BoundedMaxInstance B`. -/
theorem boundedMaxShape_uniform (B : ℕ) :
    BitComputableIn nc1Discipline.paramClass (encBoundedMaxInstance B) encUnary
      (fun a => a.entries.length) :=
  shape_uniform_of_tc (encBoundedMaxInstance B) (.shapeB B) (fun a => a.entries.length)
    (fun a => length_le_length_encList encIntBin a.entries) fun _ x => shapeB_eval B x

/-- Uniform `NC¹` extraction of the unique-maximum `{2, 3}` indicator parameters
`maxIndicatorParams a` for arbitrary-bit-width `MaxInstance`. -/
theorem maxIndicatorParams_uniform :
    BitComputableIn nc1Discipline.paramClass encMaxInstance encRatList
      (fun a => List.ofFn (maxIndicatorParams a)) := by
  refine ⟨⟨fun L => 17 * L, by fun_prop, fun a => ?_⟩, ?_, ?_⟩
  · rw [encRatList_indicator_length]
    exact Nat.mul_le_mul_left 17 (length_le_length_encList encIntBin a.entries)
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC .indicatorBit _ fun N x => ?_)
    rw [indicatorBit_eval]
    simp only [outputBitLanguage]
    rfl
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC .indicatorLen _ fun N x => ?_)
    rw [indicatorLen_eval]
    simp only [outputLenLanguage]
    rfl

/-- Uniform `NC¹` extraction of the rational parameters `maxParams a.toMaxInstance` for
bounded-entry `BoundedMaxInstance B`. -/
theorem boundedMaxParams_uniform (B : ℕ) :
    BitComputableIn nc1Discipline.paramClass (encBoundedMaxInstance B) encRatList
      (fun a => List.ofFn (maxParams a.toMaxInstance)) := by
  refine ⟨⟨fun L => 5 * L, by fun_prop, fun a => ?_⟩, ?_, ?_⟩
  · rw [encRatList_maxParams_length]
    have henc : ((encBoundedMaxInstance B) a).length = (encIntList a.entries).length := rfl
    have hl : a.entries.length ≤ (encIntList a.entries).length :=
      length_le_length_encList encIntBin a.entries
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

private def takeHeaderT : Transducer Bool Bool where
  q₀ := true
  step q b := (q && b, if q && b then [true] else [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem takeHeaderT_run_false (w : List Bool) : takeHeaderT.run false w = [] := by
  induction w with | nil => rfl | cons b w ih => simpa [takeHeaderT] using ih

private theorem takeHeaderT_run (n : ℕ) (rest : List Bool) :
    takeHeaderT.run true (List.replicate n true ++ false :: rest) = List.replicate n true := by
  induction n with
  | zero => simpa [takeHeaderT] using takeHeaderT_run_false rest
  | succ n ih => simpa [takeHeaderT, Transducer.run_cons, List.replicate_succ] using ih

private def dropHeaderT : Transducer Bool Bool where
  q₀ := false
  step
    | false, true => (false, [])
    | false, false => (true, [])
    | true, b => (true, [b])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem dropHeaderT_run_true (w : List Bool) : dropHeaderT.run true w = w := by
  induction w with | nil => rfl | cons b w ih => simpa [dropHeaderT] using ih

private theorem dropHeaderT_run (n : ℕ) (rest : List Bool) :
    dropHeaderT.run false (List.replicate n true ++ false :: rest) = rest := by
  induction n with
  | zero => simpa [dropHeaderT] using dropHeaderT_run_true rest
  | succ n ih => simpa [dropHeaderT, Transducer.run_cons, List.replicate_succ] using ih

private def frameCount'T : Transducer Bool Bool where
  q₀ := false
  step
    | false, true => (true, [])
    | false, false => (false, [true])
    | true, _ => (false, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem frameCount'T_run_delimit (w rest : List Bool) :
    frameCount'T.run false (delimit w ++ rest) = true :: frameCount'T.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [delimit_cons, Transducer.run_cons, frameCount'T] using ih

private theorem frameCount'T_run_encIntList (l : List ℤ) :
    frameCount'T.run false (encIntList l) = List.replicate l.length true := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [encIntList, encList_cons, frameCount'T_run_delimit, ← encIntList, ih, List.length_cons,
      List.replicate_succ]

private theorem delimit_replicate_true (k : ℕ) :
    delimit (List.replicate k true) = List.replicate (2 * k) true ++ [false] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, delimit_cons, ih, show 2 * (k + 1) = 2 + 2 * k by omega,
      List.replicate_add]
    rfl

private def wOf (w : List Bool) : BitString w.length := fun i => w[i.val]

private def wBit (w : List Bool) (r : ℕ) : Bool := (w.drop r).headD false

private theorem xBit_wOf (w : List Bool) (r : ℕ) : xBit (wOf w) r = wBit w r := by
  by_cases hr : r < w.length
  · simp [xBit, wOf, wBit, hr, List.head?_drop]
  · simp [xBit, wBit, hr, List.drop_eq_nil_of_le (Nat.le_of_not_lt hr)]

private theorem ofFn_wOf (w : List Bool) : List.ofFn (wOf w) = w :=
  List.ext_getElem (by simp) fun _ _ _ => by simp [wOf]

private theorem logspace_any_lt {α : Type} {enc : α ↪ List Bool}
    {r : α → ℕ} {p : α × ℕ → Bool}
    (hr : ComputableInLogSpace r enc encUnary)
    (hp : ComputableInLogSpace p (encProd enc encUnary) encBool) :
    ComputableInLogSpace (fun a => decide (∃ j < r a, p (a, j) = true)) enc encBool :=
  ((ComputableInLogSpace.bitsAny _root_.id).comp' (hr.mapToBits_range hp)).congr_fun fun _ =>
    Bool.eq_iff_iff.mpr (by simp [List.any_eq_true])

private theorem logspace_all_lt {α : Type} {enc : α ↪ List Bool}
    {r : α → ℕ} {p : α × ℕ → Bool}
    (hr : ComputableInLogSpace r enc encUnary)
    (hp : ComputableInLogSpace p (encProd enc encUnary) encBool) :
    ComputableInLogSpace (fun a => decide (∀ j < r a, p (a, j) = true)) enc encBool :=
  ((ComputableInLogSpace.bitsAll _root_.id).comp' (hr.mapToBits_range hp)).congr_fun fun _ =>
    Bool.eq_iff_iff.mpr (by simp [List.all_eq_true])

private theorem logspace_boolEq {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInLogSpace f enc encBool) (hg : ComputableInLogSpace g enc encBool) :
    ComputableInLogSpace (fun a => decide (f a = g a)) enc encBool :=
  (ComputableInLogSpace.of_finite (encIn := encProd encBool encBool)
    fun p : Bool × Bool => decide (p.1 = p.2)).comp' (ComputableInLogSpace.pair hf hg)

private theorem logspace_wBit :
    ComputableInLogSpace (fun p : List Bool × ℕ => wBit p.1 p.2)
      (encProd encBits encUnary) encBool := by
  unfold wBit
  logspace

private theorem logspace_pFirstFalse :
    ComputableInLogSpace (fun p : List Bool × ℕ => pFirstFalse (wOf p.1) p.2)
      (encProd encBits encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace
        (fun p : List Bool × ℕ => decide (p.2 < p.1.length)) _ encBool)
      (ComputableInLogSpace.bool_not logspace_wBit))
    (logspace_all_lt
      (by logspace : ComputableInLogSpace (fun p : List Bool × ℕ => p.2) _ encUnary)
      (logspace_wBit.comp' (by logspace : ComputableInLogSpace
        (fun x : (List Bool × ℕ) × ℕ => (x.1.1, x.2)) _ (encProd encBits encUnary))))).congr_fun
    fun p => by simp [pFirstFalse, xBit_wOf, Bool.and_assoc]

private theorem logspace_pTermSpan :
    ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => pTermSpan (wOf q.1.1) q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
          decide (q.1.2 < q.2) && decide (q.2 < q.1.1.length) &&
            decide ((q.2 - q.1.2) % 2 = 1)) _ encBool)
      (ComputableInLogSpace.bool_and
        (ComputableInLogSpace.bool_not (logspace_wBit.comp' (by logspace :
          ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => (q.1.1, q.1.2))
            _ (encProd encBits encUnary))))
        (ComputableInLogSpace.bool_not (logspace_wBit.comp' (by logspace :
          ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => (q.1.1, q.2))
            _ (encProd encBits encUnary))))))
    (logspace_all_lt
      (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => q.2) _ encUnary)
      (ComputableInLogSpace.bool_or
        (ComputableInLogSpace.bool_not (by logspace : ComputableInLogSpace
          (fun x : ((List Bool × ℕ) × ℕ) × ℕ => decide (x.1.1.2 < x.2)) _ encBool))
        (logspace_wBit.comp' (by logspace : ComputableInLogSpace
          (fun x : ((List Bool × ℕ) × ℕ) × ℕ => (x.1.1.1, x.2))
          _ (encProd encBits encUnary)))))).congr_fun fun q => by
    rw [Bool.eq_iff_iff]
    simp only [pTermSpan, xBit_wOf, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, ← imp_iff_not_or, and_assoc]

private theorem logspace_pIsTerm :
    ComputableInLogSpace (fun p : List Bool × ℕ => pIsTerm (wOf p.1) p.2)
      (encProd encBits encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (by logspace : ComputableInLogSpace
      (fun p : List Bool × ℕ => decide (p.2 < p.1.length)) _ encBool)
    (logspace_any_lt
      (by logspace : ComputableInLogSpace (fun p : List Bool × ℕ => p.2) _ encUnary)
      (logspace_pTermSpan.comp' (by logspace : ComputableInLogSpace
        (fun x : (List Bool × ℕ) × ℕ => ((x.1.1, x.2), x.1.2))
        _ (encProd (encProd encBits encUnary) encUnary))))).congr_fun fun p => by
    simp [pIsTerm]

private theorem logspace_pValidPrefix :
    ComputableInLogSpace (fun w : List Bool => pValidPrefix (wOf w)) encBits encBool :=
  (logspace_any_lt
    (by logspace : ComputableInLogSpace (fun w : List Bool => w.length) _ encUnary)
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace
        (fun p : List Bool × ℕ => decide (2 * p.2 + 1 < p.1.length)) _ encBool)
      (logspace_pFirstFalse.comp' (by logspace : ComputableInLogSpace
        (fun p : List Bool × ℕ => (p.1, 2 * p.2)) _ (encProd encBits encUnary))))).congr_fun
    fun w => by
    rw [Bool.eq_iff_iff]
    simp [pValidPrefix, decide_eq_true_eq, Bool.and_eq_true]

private theorem logspace_pIsStart :
    ComputableInLogSpace (fun p : List Bool × ℕ => pIsStart (wOf p.1) p.2)
      (encProd encBits encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (by logspace : ComputableInLogSpace
      (fun p : List Bool × ℕ => decide (1 ≤ p.2) && decide (p.2 < p.1.length)) _ encBool)
    (ComputableInLogSpace.bool_or
      (logspace_pFirstFalse.comp' (by logspace : ComputableInLogSpace
        (fun p : List Bool × ℕ => (p.1, p.2 - 1)) _ (encProd encBits encUnary)))
      (logspace_pIsTerm.comp' (by logspace : ComputableInLogSpace
        (fun p : List Bool × ℕ => (p.1, p.2 - 1)) _ (encProd encBits encUnary))))).congr_fun
    fun p => by
      rw [Bool.eq_iff_iff]
      simp [pIsStart, decide_eq_true_eq, Bool.and_eq_true, and_assoc]

private theorem logspace_pTwoOrMore :
    ComputableInLogSpace (fun w : List Bool => pTwoOrMore (wOf w)) encBits encBool :=
  (logspace_any_lt
    (by logspace : ComputableInLogSpace (fun w : List Bool => w.length - 1) _ encUnary)
    logspace_pIsTerm).congr_fun fun w => by simp [pTwoOrMore]

private theorem logspace_pIsFrame :
    ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => pIsFrame (wOf q.1.1) q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
          decide (1 ≤ q.1.2) && decide (q.1.2 < q.2) && decide (q.2 < q.1.1.length)) _ encBool)
      (ComputableInLogSpace.bool_and
        (logspace_pIsStart.comp' (by logspace : ComputableInLogSpace
          (fun q : (List Bool × ℕ) × ℕ => (q.1.1, q.1.2)) _ (encProd encBits encUnary)))
        (logspace_pIsTerm.comp' (by logspace : ComputableInLogSpace
          (fun q : (List Bool × ℕ) × ℕ => (q.1.1, q.2)) _ (encProd encBits encUnary)))))
    (logspace_all_lt
      (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => q.2) _ encUnary)
      (ComputableInLogSpace.bool_or
        (ComputableInLogSpace.bool_not (by logspace : ComputableInLogSpace
          (fun x : ((List Bool × ℕ) × ℕ) × ℕ => decide (x.1.1.2 ≤ x.2)) _ encBool))
        (ComputableInLogSpace.bool_not (logspace_pIsTerm.comp' (by logspace :
          ComputableInLogSpace (fun x : ((List Bool × ℕ) × ℕ) × ℕ => (x.1.1.1, x.2))
            _ (encProd encBits encUnary))))))).congr_fun
    fun q => by
    rw [Bool.eq_iff_iff]
    simp only [pIsFrame, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, ← imp_iff_not_or, and_assoc]
    exact ⟨fun ⟨h1, h2, h3, hs, ht, ha⟩ =>
        ⟨h1, h2, h3, hs, ht, fun r hr1 hr2 => ha r hr2 hr1⟩,
      fun ⟨h1, h2, h3, hs, ht, ha⟩ => ⟨h1, h2, h3, hs, ht, fun r hr2 hr1 => ha r hr1 hr2⟩⟩

private theorem logspace_pGoodData :
    ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => pGoodData (wOf q.1.1) q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
        decide (1 ≤ q.1.2) && decide (q.1.2 + 4 ≤ q.2) && decide (q.2 < q.1.1.length) &&
          decide ((q.2 - q.1.2) % 2 = 0)) _ encBool)
    (ComputableInLogSpace.bool_and
      (ComputableInLogSpace.bool_not (logspace_wBit.comp' (by logspace :
        ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => (q.1.1, q.1.2 + 1))
          _ (encProd encBits encUnary))))
      (logspace_wBit.comp' (by logspace : ComputableInLogSpace
        (fun q : (List Bool × ℕ) × ℕ => (q.1.1, q.2 - 1)) _ (encProd encBits encUnary))))).congr_fun
    fun q => by
    rw [Bool.eq_iff_iff]
    simp [pGoodData, xBit_wOf, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem logspace_pWinsAt :
    ComputableInLogSpace (fun x : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ =>
        pWinsAt (wOf x.1.1.1.1) x.1.1.1.2 x.1.1.2 x.1.2 x.2)
      (encProd (encProd (encProd (encProd encBits encUnary) encUnary) encUnary) encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace (fun x : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ =>
          decide (x.1.1.1.2 < x.1.1.1.1.length) && decide (1 ≤ x.1.1.2) &&
            decide (x.1.1.2 < x.1.2) && decide (x.1.2 < x.1.1.1.1.length) &&
            decide (3 ≤ x.2) && decide (x.2 < x.1.2 - x.1.1.2) &&
            decide (x.2 % 2 = 1) &&
            decide (x.1.1.1.2 + (x.1.2 - x.1.1.2) < x.1.1.1.1.length)) _ encBool)
      (ComputableInLogSpace.bool_and
        (ComputableInLogSpace.bool_not (logspace_wBit.comp' (by logspace :
          ComputableInLogSpace (fun x : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ =>
            (x.1.1.1.1, x.1.1.1.2 + x.2)) _ (encProd encBits encUnary))))
        (logspace_wBit.comp' (by logspace : ComputableInLogSpace
          (fun x : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => (x.1.1.1.1, x.1.1.2 + x.2))
          _ (encProd encBits encUnary)))))
    (logspace_all_lt
      (by logspace : ComputableInLogSpace
        (fun x : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => x.1.2 - x.1.1.2) _ encUnary)
      (ComputableInLogSpace.bool_or
        (ComputableInLogSpace.bool_not (by logspace : ComputableInLogSpace
          (fun y : ((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => decide (y.1.2 < y.2)) _ encBool))
        (ComputableInLogSpace.bool_or
          (ComputableInLogSpace.bool_not (by logspace : ComputableInLogSpace
            (fun y : ((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
              decide (y.2 % 2 = 1)) _ encBool))
          (logspace_boolEq
            (logspace_wBit.comp' (by logspace : ComputableInLogSpace
              (fun y : ((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
                (y.1.1.1.1.1, y.1.1.1.1.2 + y.2)) _ (encProd encBits encUnary)))
            (logspace_wBit.comp' (by logspace : ComputableInLogSpace
              (fun y : ((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
                (y.1.1.1.1.1, y.1.1.1.2 + y.2)) _ (encProd encBits encUnary)))))))).congr_fun
    fun x => by
    rw [Bool.eq_iff_iff]
    simp only [pWinsAt, xBit_wOf, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, ← imp_iff_not_or, and_assoc]

private theorem logspace_pSameLenBeats :
    ComputableInLogSpace (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
        pSameLenBeats (wOf q.1.1.1) q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encBits encUnary) encUnary) encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (by logspace : ComputableInLogSpace (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
        decide (q.1.1.2 < q.1.1.1.length) && decide (1 ≤ q.1.2) &&
          decide (q.1.2 < q.2) && decide (q.2 < q.1.1.1.length) &&
          !decide (q.1.1.2 = q.1.2) &&
          decide (q.1.1.2 + (q.2 - q.1.2) < q.1.1.1.length)) _ encBool)
    (logspace_any_lt
      (by logspace : ComputableInLogSpace
        (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.2 - q.1.2) _ encUnary)
      (ComputableInLogSpace.bool_and
        (by logspace : ComputableInLogSpace (fun x : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ =>
            decide (3 ≤ x.2) && decide (x.2 % 2 = 1)) _ encBool)
        logspace_pWinsAt))).congr_fun fun q => by
    rw [Bool.eq_iff_iff]
    simp [pSameLenBeats, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem logspace_pLenExists :
    ComputableInLogSpace (fun p : List Bool × ℕ => pLenExists (wOf p.1) p.2)
      (encProd encBits encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (by logspace : ComputableInLogSpace
      (fun p : List Bool × ℕ => decide (p.2 < p.1.length)) _ encBool)
    (logspace_any_lt
      (by logspace : ComputableInLogSpace (fun p : List Bool × ℕ => p.1.length) _ encUnary)
      (ComputableInLogSpace.bool_and
        (by logspace : ComputableInLogSpace (fun x : (List Bool × ℕ) × ℕ =>
            decide (1 ≤ x.2) && decide (x.2 + x.1.2 < x.1.1.length)) _ encBool)
        (logspace_pIsFrame.comp' (by logspace : ComputableInLogSpace
          (fun x : (List Bool × ℕ) × ℕ => ((x.1.1, x.2), x.2 + x.1.2))
          _ (encProd (encProd encBits encUnary) encUnary)))))).congr_fun fun p => by
    rw [Bool.eq_iff_iff]
    simp [pLenExists, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem logspace_pBadFrame :
    ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => pBadFrame (wOf q.1.1) q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) encBool :=
  (ComputableInLogSpace.ite_decide (by logspace : ComputableInLogSpace
      (fun q : (List Bool × ℕ) × ℕ => decide (q.1.2 = q.2)) _ encBool)
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
          decide (1 ≤ q.1.2) && decide (q.1.2 < q.1.1.length)) _ encBool)
      (ComputableInLogSpace.bool_and
        (logspace_pIsStart.comp' (by logspace : ComputableInLogSpace
          (fun q : (List Bool × ℕ) × ℕ => (q.1.1, q.1.2)) _ (encProd encBits encUnary)))
        (logspace_pIsTerm.comp' (by logspace : ComputableInLogSpace
          (fun q : (List Bool × ℕ) × ℕ => (q.1.1, q.1.2)) _ (encProd encBits encUnary)))))
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
          decide (1 ≤ q.1.2) && decide (q.1.2 < q.2) &&
            decide (q.2 < q.1.1.length)) _ encBool)
      (ComputableInLogSpace.bool_and logspace_pIsFrame
        (ComputableInLogSpace.bool_not logspace_pGoodData)))).congr_fun fun q => by
    simp only [pBadFrame]
    split_ifs <;> simp [Bool.and_assoc]

private theorem logspace_pLenGe :
    ComputableInLogSpace (fun p : List Bool × ℕ => pLenGe (wOf p.1) p.2)
      (encProd encBits encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (by logspace : ComputableInLogSpace
      (fun p : List Bool × ℕ => decide (p.2 ≤ p.1.length)) _ encBool)
    (logspace_any_lt
      (by logspace : ComputableInLogSpace (fun p : List Bool × ℕ => p.1.length) _ encUnary)
      (ComputableInLogSpace.bool_and
        (by logspace : ComputableInLogSpace
          (fun x : (List Bool × ℕ) × ℕ => decide (x.1.2 ≤ x.2)) _ encBool)
        (logspace_pLenExists.comp' (by logspace : ComputableInLogSpace
          (fun x : (List Bool × ℕ) × ℕ => (x.1.1, x.2))
          _ (encProd encBits encUnary)))))).congr_fun fun p => by
    rw [Bool.eq_iff_iff]
    simp [pLenGe, Bool.and_eq_true, decide_eq_true_eq]

private theorem logspace_pBeatsOrNotFrame :
    ComputableInLogSpace (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
        pBeatsOrNotFrame (wOf q.1.1.1) q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encBits encUnary) encUnary) encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (by logspace : ComputableInLogSpace (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
        decide (q.1.1.2 < q.1.1.1.length) && decide (1 ≤ q.1.2) &&
          decide (q.1.2 < q.2) && decide (q.2 < q.1.1.1.length)) _ encBool)
    (ComputableInLogSpace.bool_or
      (by logspace : ComputableInLogSpace (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
          decide (q.1.1.2 = q.1.2) || decide (q.1.1.2 = 0)) _ encBool)
      (ComputableInLogSpace.ite_decide (by logspace : ComputableInLogSpace
          (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
            decide (q.1.1.2 + (q.2 - q.1.2) < q.1.1.1.length)) _ encBool)
        (ComputableInLogSpace.bool_or
          (ComputableInLogSpace.bool_not (logspace_pIsFrame.comp' (by logspace :
            ComputableInLogSpace (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
              ((q.1.1.1, q.1.1.2), q.1.1.2 + (q.2 - q.1.2)))
              _ (encProd (encProd encBits encUnary) encUnary))))
          logspace_pSameLenBeats)
        (ComputableInLogSpace.const true)))).congr_fun fun q => by
    rw [Bool.eq_iff_iff]
    simp [pBeatsOrNotFrame, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, and_assoc]

private theorem logspace_pAnyBad :
    ComputableInLogSpace (fun w : List Bool => pAnyBad (wOf w)) encBits encBool :=
  (logspace_any_lt
    (by logspace : ComputableInLogSpace (fun w : List Bool => w.length) _ encUnary)
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace
        (fun p : List Bool × ℕ => decide (p.2 < p.1.length)) _ encBool)
      (logspace_any_lt
        (by logspace : ComputableInLogSpace (fun p : List Bool × ℕ => p.1.length) _ encUnary)
        logspace_pBadFrame))).congr_fun fun w => by
    simp [pAnyBad, pBadAtS]

private theorem logspace_pStrictMax :
    ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => pStrictMax (wOf q.1.1) q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
        decide (1 ≤ q.1.2) && decide (q.1.2 < q.2) && decide (q.2 < q.1.1.length)) _ encBool)
    (ComputableInLogSpace.bool_and logspace_pIsFrame
      (ComputableInLogSpace.bool_and
        (ComputableInLogSpace.bool_not (logspace_pLenGe.comp' (by logspace :
          ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
            (q.1.1, q.2 - q.1.2 + 1)) _ (encProd encBits encUnary))))
        (ComputableInLogSpace.bool_and
          (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
              decide (1 ≤ q.1.2) && decide (q.1.2 < q.2) &&
                decide (q.2 < q.1.1.length)) _ encBool)
          (logspace_all_lt
            (by logspace : ComputableInLogSpace
              (fun q : (List Bool × ℕ) × ℕ => q.1.1.length) _ encUnary)
            (logspace_pBeatsOrNotFrame.comp' (by logspace : ComputableInLogSpace
              (fun x : ((List Bool × ℕ) × ℕ) × ℕ => (((x.1.1.1, x.2), x.1.1.2), x.1.2))
              _ (encProd (encProd (encProd encBits encUnary) encUnary) encUnary)))))))).congr_fun
    fun q => by
    rw [Bool.eq_iff_iff]
    simp [pStrictMax, pAllSameLenBeats, Bool.and_eq_true,
      decide_eq_true_eq, and_assoc]

private theorem logspace_pValidCore :
    ComputableInLogSpace (fun w : List Bool => pValidCore (wOf w)) encBits encBool :=
  (ComputableInLogSpace.bool_and logspace_pValidPrefix
    (ComputableInLogSpace.bool_and
      (ComputableInLogSpace.bool_and
        (by logspace : ComputableInLogSpace (fun w : List Bool => decide (0 < w.length)) _ encBool)
        (logspace_pIsTerm.comp' (by logspace : ComputableInLogSpace
          (fun w : List Bool => (w, w.length - 1)) _ (encProd encBits encUnary))))
      (ComputableInLogSpace.bool_and logspace_pTwoOrMore
        (ComputableInLogSpace.bool_and (ComputableInLogSpace.bool_not logspace_pAnyBad)
          (logspace_any_lt
            (by logspace : ComputableInLogSpace (fun w : List Bool => w.length) _ encUnary)
            (ComputableInLogSpace.bool_and
              (by logspace : ComputableInLogSpace (fun p : List Bool × ℕ =>
                  decide (1 ≤ p.2) && decide (p.2 < p.1.length)) _ encBool)
              (logspace_any_lt
                (by logspace : ComputableInLogSpace
                  (fun p : List Bool × ℕ => p.1.length) _ encUnary)
                logspace_pStrictMax))))))).congr_fun fun w => by
    simp [pValidCore, pUniqueMax, pStrictMaxAtS, Bool.and_assoc]

private theorem logspace_pEqB (B : ℕ) :
    ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => pEqB B (wOf q.1.1) q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
        decide (1 ≤ q.1.2) && decide (q.1.2 < q.2) && decide (q.2 < q.1.1.length) &&
          decide (q.2 - q.1.2 = 2 * (B.size + 1))) _ encBool)
    (logspace_all_lt (ComputableInLogSpace.const B.size) (logspace_boolEq
      (logspace_wBit.comp' (by logspace : ComputableInLogSpace
        (fun x : ((List Bool × ℕ) × ℕ) × ℕ => (x.1.1.1, x.1.1.2 + 3 + 2 * x.2))
        _ (encProd encBits encUnary)))
      (computableInLogSpace_unaryTestBit.comp' (by logspace : ComputableInLogSpace
        (fun x : ((List Bool × ℕ) × ℕ) × ℕ => (x.2, B))
        _ (encProd encUnary encUnary)))))).congr_fun fun q => by
    rw [Bool.eq_iff_iff]
    simp [pEqB, xBit_wOf, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem logspace_pLtBAt (B : ℕ) :
    ComputableInLogSpace (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
        pLtBAt B (wOf q.1.1.1) q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encBits encUnary) encUnary) encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
          decide (1 ≤ q.1.1.2) && decide (q.1.1.2 < q.1.2) &&
            decide (q.1.2 < q.1.1.1.length) &&
            decide (q.1.2 - q.1.1.2 = 2 * (B.size + 1)) && decide (q.2 < B.size)) _ encBool)
      (ComputableInLogSpace.bool_and
        (computableInLogSpace_unaryTestBit.comp' (by logspace : ComputableInLogSpace
          (fun q : ((List Bool × ℕ) × ℕ) × ℕ => (q.2, B)) _ (encProd encUnary encUnary)))
        (ComputableInLogSpace.bool_not (logspace_wBit.comp' (by logspace :
          ComputableInLogSpace (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
            (q.1.1.1, q.1.1.2 + 3 + 2 * q.2)) _ (encProd encBits encUnary))))))
    (logspace_all_lt
      (by logspace : ComputableInLogSpace
        (fun q : ((List Bool × ℕ) × ℕ) × ℕ => B.size - q.2) _ encUnary)
      (ComputableInLogSpace.bool_or
        (ComputableInLogSpace.bool_not (by logspace : ComputableInLogSpace
          (fun x : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => decide (1 ≤ x.2)) _ encBool))
        (logspace_boolEq
          (logspace_wBit.comp' (by logspace : ComputableInLogSpace
            (fun x : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ =>
              (x.1.1.1.1, x.1.1.1.2 + 3 + 2 * (x.1.2 + x.2))) _ (encProd encBits encUnary)))
          (computableInLogSpace_unaryTestBit.comp' (by logspace : ComputableInLogSpace
            (fun x : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => (x.1.2 + x.2, B))
            _ (encProd encUnary encUnary))))))).congr_fun fun q => by
    rw [Bool.eq_iff_iff]
    simp only [pLtBAt, xBit_wOf, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, ← imp_iff_not_or, and_assoc]

private theorem logspace_pAnyBadB (B : ℕ) :
    ComputableInLogSpace (fun w : List Bool => pAnyBadB B (wOf w)) encBits encBool :=
  let hpLeB : ComputableInLogSpace
      (fun q : (List Bool × ℕ) × ℕ => pLeB B (wOf q.1.1) q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) encBool :=
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
          decide (1 ≤ q.1.2) && decide (q.1.2 < q.2) &&
            decide (q.2 < q.1.1.length)) _ encBool)
      (ComputableInLogSpace.bool_or
        (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
            decide (q.2 - q.1.2 < 2 * (B.size + 1))) _ encBool)
        (ComputableInLogSpace.bool_and
          (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
              decide (q.2 - q.1.2 = 2 * (B.size + 1))) _ encBool)
          (ComputableInLogSpace.bool_or (logspace_pEqB B)
            (logspace_any_lt (ComputableInLogSpace.const B.size) (logspace_pLtBAt B)))))).congr_fun
      fun q => by
        rw [Bool.eq_iff_iff]
        simp [pLeB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
  (logspace_any_lt
    (by logspace : ComputableInLogSpace (fun w : List Bool => w.length) _ encUnary)
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace
        (fun p : List Bool × ℕ => decide (p.2 < p.1.length)) _ encBool)
      (logspace_any_lt
        (by logspace : ComputableInLogSpace (fun p : List Bool × ℕ => p.1.length) _ encUnary)
        (ComputableInLogSpace.bool_and
          (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
              decide (1 ≤ q.1.2) && decide (q.1.2 < q.2) &&
                decide (q.2 < q.1.1.length)) _ encBool)
          (ComputableInLogSpace.bool_and logspace_pIsFrame
            (ComputableInLogSpace.bool_not hpLeB)))))).congr_fun fun w => by
    simp [pAnyBadB, pBadBAtS, pBadFrameB, Bool.and_assoc]

private theorem logspace_invRatBit :
    ComputableInLogSpace (fun p : ℕ × ℕ => invRatBit p.2 p.1)
      (encProd encUnary encUnary) encBool :=
  (ComputableInLogSpace.ite_decide (by logspace : ComputableInLogSpace
      (fun p : ℕ × ℕ => decide (p.1 = 2 * p.2.size + 10)) _ encBool)
    (ComputableInLogSpace.const false)
    (ComputableInLogSpace.ite_decide (by logspace : ComputableInLogSpace
        (fun p : ℕ × ℕ => decide (p.1 % 2 = 0)) _ encBool)
      (ComputableInLogSpace.const true)
      (ComputableInLogSpace.ite (by
          logspace : ComputableInLogSpace (fun p : ℕ × ℕ =>
            decide (p.1 / 2 = 0) || decide (p.1 / 2 = 2) || decide (p.1 / 2 = 3)) _ encBool)
        (ComputableInLogSpace.const true)
        (ComputableInLogSpace.ite_decide (by logspace : ComputableInLogSpace
            (fun p : ℕ × ℕ => decide (p.1 / 2 < 5)) _ encBool)
          (ComputableInLogSpace.const false)
          (computableInLogSpace_unaryTestBit.comp' (by logspace : ComputableInLogSpace
            (fun p : ℕ × ℕ => (p.1 / 2 - 5, p.2)) _ (encProd encUnary encUnary))))))).congr_fun
    fun p => by simp [invRatBit, Bool.or_eq_true, decide_eq_true_eq, Bool.or_assoc]

private theorem mem_NC_of_valid_pred {α : Type} (enc : α ↪ List Bool) (lenFn : α → ℕ)
    (hdrop : ∀ a k, encBitQuery enc (k, a) = List.replicate (2 * k) true ++ false :: enc a)
    (hcount : ∀ a, frameCount'T.run false (enc a) = List.replicate (lenFn a) true)
    (valid : List Bool → Bool) (hvalid : ComputableInLogSpace valid encBits encBool)
    (hvalid_iff : ∀ w, valid w = true ↔ ∃ (a : α) (k : ℕ), w = encBitQuery enc (k, a))
    (pred : ℕ → ℕ → Bool)
    (hpred : ComputableInLogSpace (fun p : ℕ × ℕ => pred p.1 p.2)
      (encProd encUnary encUnary) encBool) :
    {w : List Bool | ∃ a k, w = encBitQuery enc (k, a) ∧ pred k (lenFn a) = true} ∈
      LogspaceUniformNCAll := by
  have hK : ComputableInLogSpace (fun w : List Bool => (takeHeaderT.run true w).length / 2)
      encBits encUnary :=
    ComputableInLogSpace.unaryDiv
      (ComputableInLogSpace.bitsLength.comp (takeHeaderT.computableInLogSpace fun _ => rfl))
      (ComputableInLogSpace.const 2)
  have hd : ComputableInLogSpace (dropHeaderT.run false) encBits encBits :=
    dropHeaderT.computableInLogSpace fun _ => rfl
  have hf : ComputableInLogSpace (frameCount'T.run false) encBits encBits :=
    frameCount'T.computableInLogSpace fun _ => rfl
  have hM : ComputableInLogSpace
      (fun w : List Bool => (frameCount'T.run false (dropHeaderT.run false w)).length)
      encBits encUnary :=
    ComputableInLogSpace.bitsLength.comp (hf.comp hd)
  have hP := hpred.comp' (ComputableInLogSpace.pair hK hM)
  have hKM : ∀ (a : α) (k : ℕ),
      (takeHeaderT.run true (encBitQuery enc (k, a))).length / 2 = k ∧
      (frameCount'T.run false (dropHeaderT.run false (encBitQuery enc (k, a)))).length =
        lenFn a := fun a k =>
    ⟨by rw [hdrop, takeHeaderT_run, List.length_replicate]
        omega,
     by rw [hdrop, dropHeaderT_run, hcount, List.length_replicate]⟩
  refine mem_LogspaceUniformNCAll.mpr ⟨2, NL_subset_logspaceUniformNC_two (L_subset_NL
    ⟨_, ComputableInLogSpace.bool_and hvalid hP, fun w => ?_⟩)⟩
  simp only [Set.mem_ofPred_eq, Bool.and_eq_true]
  refine ⟨fun ⟨a, k, hw, hk⟩ => ?_, fun ⟨hv, hchk⟩ => ?_⟩
  · refine ⟨(hvalid_iff w).mpr ⟨a, k, hw⟩, ?_⟩
    subst hw
    rwa [(hKM a k).1, (hKM a k).2]
  · obtain ⟨a, k, rfl⟩ := (hvalid_iff w).mp hv
    rw [(hKM a k).1, (hKM a k).2] at hchk
    exact ⟨a, k, rfl, hchk⟩

private theorem init_uniform_of_valid {α : Type} (enc : α ↪ List Bool) (lenFn : α → ℕ)
    (h2 : ∀ a, 2 ≤ lenFn a) (hlen : ∀ a, lenFn a ≤ (enc a).length)
    (hdrop : ∀ a k, encBitQuery enc (k, a) = List.replicate (2 * k) true ++ false :: enc a)
    (hcount : ∀ a, frameCount'T.run false (enc a) = List.replicate (lenFn a) true)
    (valid : List Bool → Bool) (hvalid : ComputableInLogSpace valid encBits encBool)
    (hvalid_iff : ∀ w, valid w = true ↔ ∃ (a : α) (k : ℕ), w = encBitQuery enc (k, a)) :
    BitComputableIn nc1Discipline.initClass enc encRatList
      (fun a => List.ofFn fun _ : Fin (lenFn a) => ((lenFn a : ℚ))⁻¹) := by
  have hlenP : ComputableInLogSpace (fun p : ℕ × ℕ => decide (p.1 < p.2 * (2 * p.2.size + 11)))
      (encProd encUnary encUnary) encBool := by logspace
  have hbitP : ComputableInLogSpace (fun p : ℕ × ℕ =>
      decide (p.1 < p.2 * (2 * p.2.size + 11)) && invRatBit p.2 (p.1 % (2 * p.2.size + 11)))
      (encProd encUnary encUnary) encBool :=
    ComputableInLogSpace.bool_and hlenP (logspace_invRatBit.comp' (by
      logspace : ComputableInLogSpace (fun p : ℕ × ℕ =>
        (p.1 % (2 * p.2.size + 11), p.2)) _ (encProd encUnary encUnary)))
  refine ⟨⟨fun L => 2 * L ^ 2 + 11 * L, by fun_prop, fun a => ?_⟩, ?_, ?_⟩
  · have hm : 0 < lenFn a := Nat.lt_of_lt_of_le (by omega) (h2 a)
    have hl := hlen a
    rw [encRatList_inv_length (lenFn a) hm]
    calc lenFn a * (2 * (lenFn a).size + 11)
        ≤ lenFn a * (2 * lenFn a + 11) := Nat.mul_le_mul_left _
          (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.size_le.mpr Nat.lt_two_pow_self)) 11)
      _ ≤ (enc a).length * (2 * (enc a).length + 11) :=
          Nat.mul_le_mul hl (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hl) 11)
      _ = 2 * (enc a).length ^ 2 + 11 * (enc a).length := by ring
  · suffices h : outputBitLanguage enc encRatList
        (fun a => List.ofFn fun _ : Fin (lenFn a) => ((lenFn a : ℚ))⁻¹) =
      {w | ∃ a k, w = encBitQuery enc (k, a) ∧
        (decide (k < lenFn a * (2 * (lenFn a).size + 11)) &&
          invRatBit (lenFn a) (k % (2 * (lenFn a).size + 11))) = true} by
      rw [h]
      exact mem_NC_of_valid_pred enc lenFn hdrop hcount valid hvalid hvalid_iff
        (fun k m =>
          decide (k < m * (2 * m.size + 11)) && invRatBit m (k % (2 * m.size + 11))) hbitP
    ext w
    simp only [outputBitLanguage, Set.mem_ofPred_eq]
    refine exists_congr fun a => exists_congr fun k => and_congr_right fun _ => ?_
    have hm : 0 < lenFn a := Nat.lt_of_lt_of_le (by omega) (h2 a)
    simp [encRatList_inv_getElem?_iff (lenFn a) hm]
  · suffices h : outputLenLanguage enc encRatList
        (fun a => List.ofFn fun _ : Fin (lenFn a) => ((lenFn a : ℚ))⁻¹) =
      {w | ∃ a k, w = encBitQuery enc (k, a) ∧
        decide (k < lenFn a * (2 * (lenFn a).size + 11)) = true} by
      rw [h]
      exact mem_NC_of_valid_pred enc lenFn hdrop hcount valid hvalid hvalid_iff
        (fun k m => decide (k < m * (2 * m.size + 11))) hlenP
    ext w
    simp only [outputLenLanguage, Set.mem_ofPred_eq]
    refine exists_congr fun a => exists_congr fun k => and_congr_right fun _ => ?_
    have hm : 0 < lenFn a := Nat.lt_of_lt_of_le (by omega) (h2 a)
    simp [encRatList_inv_length (lenFn a) hm]

private theorem encBitQuery_eq {α : Type} (enc : α ↪ List Bool) (a : α) (k : ℕ) :
    encBitQuery enc (k, a) = List.replicate (2 * k) true ++ false :: enc a := by
  dsimp only [encBitQuery]
  rw [encProd_apply, encUnary_apply, delimit_replicate_true, List.append_assoc]
  rfl

/-- Uniform `NC` (`LogspaceUniformNCAll`) initialization of the simplex barycenter `(1/m, ..., 1/m)`
for arbitrary-bit-width `MaxInstance`, via `L ⊆ NL ⊆ LogspaceUniformNC 2`. -/
theorem maxInit_uniform :
    BitComputableIn nc1Discipline.initClass encMaxInstance encRatList
      (fun a => List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹) :=
  init_uniform_of_valid encMaxInstance (fun a => a.entries.length) (fun a => a.two_le_length)
    (fun a => length_le_length_encList encIntBin a.entries) (encBitQuery_eq encMaxInstance)
    (fun a => frameCount'T_run_encIntList a.entries) (fun w => pValidCore (wOf w))
    logspace_pValidCore fun w =>
      ⟨fun h => by
         obtain ⟨a, k, hx⟩ := pValidCore_mp (wOf w) h
         exact ⟨a, k, by simpa [ofFn_wOf] using hx⟩,
       fun ⟨a, k, hw⟩ => pValidCore_mpr (wOf w) a k (by simpa [ofFn_wOf] using hw)⟩

/-- Uniform `NC` (`LogspaceUniformNCAll`) initialization of the simplex barycenter `(1/m, ..., 1/m)`
for bounded-entry `BoundedMaxInstance B`, via `L ⊆ NL ⊆ LogspaceUniformNC 2`. -/
theorem boundedMaxInit_uniform (B : ℕ) :
    BitComputableIn nc1Discipline.initClass (encBoundedMaxInstance B) encRatList
      (fun a => List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹) :=
  init_uniform_of_valid (encBoundedMaxInstance B) (fun a => a.entries.length)
    (fun a => a.two_le_length) (fun a => length_le_length_encList encIntBin a.entries)
    (encBitQuery_eq (encBoundedMaxInstance B))
    (fun a => frameCount'T_run_encIntList a.entries)
    (fun w => pValidCore (wOf w) && !pAnyBadB B (wOf w))
    (ComputableInLogSpace.bool_and logspace_pValidCore
      (ComputableInLogSpace.bool_not (logspace_pAnyBadB B)))
    fun w => ⟨fun h => by
        simp only [Bool.and_eq_true] at h
        obtain ⟨a, k, hx⟩ := pValidCore_mp (wOf w) h.1
        rw [ofFn_wOf] at hx
        exact ⟨⟨a, (pAnyBadB_of_encProd_iff B (wOf w) a
          (by simpa [ofFn_wOf] using hx)).mp h.2⟩, k, hx⟩,
      fun ⟨a, k, hw⟩ => by
        have hw' : List.ofFn (wOf w) = encProd encUnary encMaxInstance (k, a.toMaxInstance) := by
          rw [ofFn_wOf, hw, encBitQuery_eq, encProd_apply, encUnary_apply, delimit_replicate_true,
            List.append_assoc]
          rfl
        exact Bool.and_eq_true_iff.mpr ⟨pValidCore_mpr (wOf w) a.toMaxInstance k hw',
          (pAnyBadB_of_encProd_iff B (wOf w) a.toMaxInstance hw').mpr a.le_bound⟩⟩

end Cslib.Complexity.ContinuousTime
