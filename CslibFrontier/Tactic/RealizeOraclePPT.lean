/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Probabilistic.Finite
public import CslibFrontier.Computability.Probabilistic.Oracle.CachedSampler
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Computability.Probabilistic.Oracle.Guard
public import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
public import CslibFrontier.Computability.Probabilistic.Oracle.RunState
public import CslibFrontier.Computability.Probabilistic.Oracle.SingleOracle
public import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
public import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
public import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
public import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
public import CslibFrontier.Computability.Probabilistic.Traverse
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
public import CslibFrontier.Tactic.EncLen
public import CslibFrontier.Tactic.RealizePPT
public import CslibFrontier.Tactic.SuppCases
public meta import Lean.Elab.Tactic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.BitString

/-!
# Syntax-directed oracle-PPT lowering (`@[oracle_ppt]` and `realize_oracle_ppt`)

Provides the scoped `@[oracle_ppt]` certificate registry and the deterministic syntax-directed
tactic `realize_oracle_ppt` for lowering `IsOraclePPT`, `IsOraclePPTOn`, `IsPPT`, `IsPPTOn`, and
`ComputableInPolyTime` goals across `StateT` handlers and stateful/stateless oracle substitution,
bounded oracle loops (`replicate`, `List.mapM`, `List.foldlM`, `Fin.foldlM`, `OracleComp.iterate`),
framed `enc_structure`/`dec_structure`/`PartialDecoder` records (including unopened namespaces and
`let`-sharing), and `OracleCodec` / big-endian byte-string codecs.

Pure deterministic and closed-PPT subgoals delegate to `realize_ppt`, caller theorems tagged
`@[oracle_ppt]` (`local`/`scoped`/global) are tried first, and multi-channel handlers on finite
nullary inductives split automatically via `finite_cases`.

## Main definitions

* `oracle_ppt`: scoped attribute registering `IsOraclePPT`, `IsOraclePPTOn`, `IsPPT`, `IsPPTOn`,
  and `ComputableInPolyTime` lemmas for `realize_oracle_ppt`.
* `realize_oracle_ppt`: syntax-directed lowering tactic for oracle-PPT, PPT, and polynomial-time
  goals.

## Main results

* `Cslib.Probability.IsOraclePPTOn.replicate`, `.replicate_bool`, `.mapMWith`,
  `.iterateWith_of_finite`, `.foldlMWith_of_bounded_growth`, `.foldlMWith_of_finite`,
  `.finFoldlM_of_bounded_growth`, `.finFoldlM_of_finite`: bounded oracle loop certificates.
* `Cslib.Probability.IsOraclePPTOn.functionOracle_open`, `.functionOracle_stateless`,
  `Cslib.Probability.IsPPTOn.functionOracle_state`, `.functionOracle_stateless`: default-free
  `OracleCodec.functionOracle` handler certificates (with `OracleCodec.adapt` lowered via
  `OracleCodec.run_adapt` / `OracleCodec.interpret_adapt`).
* `Cslib.Crypto.computableInPolyTime_bytesToBitsBE`,
  `Cslib.Crypto.computableInPolyTime_byteBitsBE`,
  `Cslib.Crypto.computableInPolyTime_fixedBytes_toList`: polynomial-time big-endian byte-codec
  bridges.
-/

public section

open Cslib Cslib.Probability Turing.MultiTapeTM

/-! ### Polynomial-time big-endian byte-string and `OracleCodec` bridges -/

namespace Cslib.Crypto

/-- Converting a single `Byte` to its eight big-endian bits is computable in polynomial time
under any byte encoding. -/
theorem computableInPolyTime_byteBitsBE (encByte : Byte ↪ List Bool) :
    ComputableInPolyTime byteBitsBE encByte encBits :=
  ComputableInPolyTime.of_finite byteBitsBE

/-- Serializing a framed byte list via `bytesToBitsBE` is computable in polynomial time under
any byte encoding. -/
theorem computableInPolyTime_bytesToBitsBE (encByte : Byte ↪ List Bool) :
    ComputableInPolyTime bytesToBitsBE (encList encByte) encBits := by
  have heq : bytesToBitsBE = fun xs : List Byte => xs.flatMap byteBitsBE := by
    funext xs
    induction xs with
    | nil => rfl
    | cons b bs ih => simp only [bytesToBitsBE, List.flatMap_cons, ih]
  rw [heq]
  exact ComputableInPolyTime.flatMapToBitsWithInput ComputableInPolyTime.id'
    ((computableInPolyTime_byteBitsBE encByte).comp (ComputableInPolyTime.snd _ encByte))

/-- Converting `FixedBytes n` to a framed `List Byte` via `FixedBytes.toList` is computable in
polynomial time from any fixed-byte encoding to any byte-list encoding. -/
theorem computableInPolyTime_fixedBytes_toList (n : ℕ)
    (encIn : FixedBytes n ↪ List Bool) (encByte : Byte ↪ List Bool) :
    ComputableInPolyTime (FixedBytes.toList (n := n)) encIn (encList encByte) :=
  ComputableInPolyTime.of_finite FixedBytes.toList

end Cslib.Crypto

namespace Cslib.OracleCodec

/-! ### Compositional `ComputableInPolyTime` lemmas for `OracleCodec` -/

section CodecPolyTime

variable {Op Op₁ Op₂ Q Q₁ Q₂ Q' R R' : Type}
  {spec : Q → Type} {spec' : Q' → Type} {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type}
  {opEnc : Op ↪ List Bool} {op₁Enc : Op₁ ↪ List Bool} {op₂Enc : Op₂ ↪ List Bool}
  {qEnc : Q ↪ List Bool} {q₁Enc : Q₁ ↪ List Bool} {q₂Enc : Q₂ ↪ List Bool}
  {q'Enc : Q' ↪ List Bool} {rEnc : R ↪ List Bool} {r'Enc : R' ↪ List Bool}

/-- `OracleCodec.id` encodes queries in polynomial time. -/
theorem computableInPolyTime_id_encodeQuery (opEnc : Op ↪ List Bool) :
    ComputableInPolyTime (OracleCodec.id Op).encodeQuery
      (encProd opEnc encBits) (encProd opEnc encBits) :=
  ComputableInPolyTime.id'

/-- `OracleCodec.id` decodes queries in polynomial time. -/
theorem computableInPolyTime_id_decodeQuery (opEnc : Op ↪ List Bool) :
    ComputableInPolyTime (OracleCodec.id Op).decodeQuery
      (encProd opEnc encBits) (encSilentOption (encProd opEnc encBits)) :=
  ComputableInPolyTime.optionSome _

/-- `OracleCodec.id` encodes replies in polynomial time. -/
theorem computableInPolyTime_id_encodeReply (opEnc : Op ↪ List Bool) :
    ComputableInPolyTime
      (fun p : (Op × List Bool) × List Bool => (OracleCodec.id Op).encodeReply p.1 p.2)
      (encProd (encProd opEnc encBits) encBits) encBits :=
  ComputableInPolyTime.snd _ encBits

/-- `OracleCodec.bitStrings n w` encodes queries in polynomial time. -/
theorem computableInPolyTime_bitStrings_encodeQuery (n w : ℕ) :
    ComputableInPolyTime (OracleCodec.bitStrings n w).encodeQuery
      (encBitString n) (encProd encUnit encBits) :=
  (ComputableInPolyTime.const ()).prod
    (ComputableInPolyTime.encoding_comp (output := encBitString n) ComputableInPolyTime.id')

/-- `OracleCodec.bitStrings n w` decodes queries in polynomial time. -/
theorem computableInPolyTime_bitStrings_decodeQuery (n w : ℕ) :
    ComputableInPolyTime (OracleCodec.bitStrings n w).decodeQuery
      (encProd encUnit encBits) (encSilentOption (encBitString n)) := by
  change ComputableInPolyTime
    (fun req : Unit × List Bool =>
      if req.2.length = n then some ((Decoder.bitString n).decode req.2) else none)
    (encProd encUnit encBits) (encSilentOption (encBitString n))
  realize_ppt

/-- `OracleCodec.bitStrings n w` encodes replies in polynomial time. -/
theorem computableInPolyTime_bitStrings_encodeReply (n w : ℕ) :
    ComputableInPolyTime
      (fun p : Cslib.BitString n × Cslib.BitString w =>
        (OracleCodec.bitStrings n w).encodeReply p.1 p.2)
      (encProd (encBitString n) (encBitString w)) encBits :=
  ComputableInPolyTime.encoding_comp (ComputableInPolyTime.snd (encBitString n) (encBitString w))

/-- `OracleCodec.withOp` preserves polynomial-time query encoding. -/
theorem computableInPolyTime_withOp_encodeQuery (c : OracleCodec Unit Q fun _ => R)
    (henc : ComputableInPolyTime c.encodeQuery qEnc (encProd encUnit encBits)) :
    ComputableInPolyTime (OracleCodec.withOp Op c).encodeQuery
      (encProd opEnc qEnc) (encProd opEnc encBits) := by
  change ComputableInPolyTime (fun q : Op × Q => (q.1, (c.encodeQuery q.2).2))
    (encProd opEnc qEnc) (encProd opEnc encBits)
  realize_ppt

/-- `OracleCodec.withOp` preserves polynomial-time query decoding. -/
theorem computableInPolyTime_withOp_decodeQuery (c : OracleCodec Unit Q fun _ => R)
    (hdec : ComputableInPolyTime c.decodeQuery (encProd encUnit encBits) (encSilentOption qEnc)) :
    ComputableInPolyTime (OracleCodec.withOp Op c).decodeQuery
      (encProd opEnc encBits) (encSilentOption (encProd opEnc qEnc)) := by
  change ComputableInPolyTime
    (fun req : Op × List Bool => (c.decodeQuery ((), req.2)).map (fun q => (req.1, q)))
    (encProd opEnc encBits) (encSilentOption (encProd opEnc qEnc))
  realize_ppt

/-- `OracleCodec.withOp` preserves polynomial-time reply encoding. -/
theorem computableInPolyTime_withOp_encodeReply (c : OracleCodec Unit Q fun _ => R)
    (henc : ComputableInPolyTime (fun p : Q × R => c.encodeReply p.1 p.2)
      (encProd qEnc rEnc) encBits) :
    ComputableInPolyTime (fun p : (Op × Q) × R => (OracleCodec.withOp Op c).encodeReply p.1 p.2)
      (encProd (encProd opEnc qEnc) rEnc) encBits :=
  ComputableInPolyTime.comp' henc
    (((ComputableInPolyTime.snd opEnc qEnc).comp (ComputableInPolyTime.fst _ rEnc)).prod
      (ComputableInPolyTime.snd _ rEnc))

/-- `OracleCodec.sum` preserves polynomial-time query encoding. -/
theorem computableInPolyTime_sum_encodeQuery
    (c₁ : OracleCodec Op₁ Q₁ spec₁) (c₂ : OracleCodec Op₂ Q₂ spec₂)
    (h₁ : ComputableInPolyTime c₁.encodeQuery q₁Enc (encProd op₁Enc encBits))
    (h₂ : ComputableInPolyTime c₂.encodeQuery q₂Enc (encProd op₂Enc encBits)) :
    ComputableInPolyTime (c₁.sum c₂).encodeQuery
      (encSum q₁Enc q₂Enc) (encProd (encSum op₁Enc op₂Enc) encBits) := by
  have heq : (c₁.sum c₂).encodeQuery = fun q : Q₁ ⊕ Q₂ =>
      q.elim (fun x => (Sum.inl (c₁.encodeQuery x).1, (c₁.encodeQuery x).2))
        (fun y => (Sum.inr (c₂.encodeQuery y).1, (c₂.encodeQuery y).2)) := by
    funext q
    cases q <;> rfl
  rw [heq]
  realize_ppt

/-- `OracleCodec.sum` preserves polynomial-time query decoding. -/
theorem computableInPolyTime_sum_decodeQuery
    (c₁ : OracleCodec Op₁ Q₁ spec₁) (c₂ : OracleCodec Op₂ Q₂ spec₂)
    (h₁ : ComputableInPolyTime c₁.decodeQuery (encProd op₁Enc encBits) (encSilentOption q₁Enc))
    (h₂ : ComputableInPolyTime c₂.decodeQuery (encProd op₂Enc encBits) (encSilentOption q₂Enc)) :
    ComputableInPolyTime (c₁.sum c₂).decodeQuery
      (encProd (encSum op₁Enc op₂Enc) encBits) (encSilentOption (encSum q₁Enc q₂Enc)) := by
  have heq : (c₁.sum c₂).decodeQuery = fun req : (Op₁ ⊕ Op₂) × List Bool =>
      req.1.elim (fun op => (c₁.decodeQuery (op, req.2)).map Sum.inl)
        (fun op => (c₂.decodeQuery (op, req.2)).map Sum.inr) := by
    funext ⟨op, bits⟩
    cases op <;> rfl
  rw [heq]
  realize_ppt

/-- `OracleCodec.comap` preserves polynomial-time query encoding. -/
theorem computableInPolyTime_comap_encodeQuery
    (c : OracleCodec Op Q spec) (e : Q' ≃ Q) (reply : (q : Q') → spec' q ↪ spec (e q))
    (henc : ComputableInPolyTime c.encodeQuery qEnc (encProd opEnc encBits))
    (he : ComputableInPolyTime e q'Enc qEnc) :
    ComputableInPolyTime (c.comap e reply).encodeQuery q'Enc (encProd opEnc encBits) :=
  henc.comp he

/-- `OracleCodec.comap` preserves polynomial-time query decoding. -/
theorem computableInPolyTime_comap_decodeQuery
    (c : OracleCodec Op Q spec) (e : Q' ≃ Q) (reply : (q : Q') → spec' q ↪ spec (e q))
    (hdec : ComputableInPolyTime c.decodeQuery (encProd opEnc encBits) (encSilentOption qEnc))
    (hesymm : ComputableInPolyTime e.symm qEnc q'Enc) :
    ComputableInPolyTime (c.comap e reply).decodeQuery
      (encProd opEnc encBits) (encSilentOption q'Enc) := by
  change ComputableInPolyTime (fun req => (c.decodeQuery req).map e.symm)
    (encProd opEnc encBits) (encSilentOption q'Enc)
  realize_ppt

/-- `OracleCodec.comap` preserves polynomial-time reply encoding for uniform reply types. -/
theorem computableInPolyTime_comap_encodeReply
    (c : OracleCodec Op Q fun _ => R) (e : Q' ≃ Q) (reply : (q : Q') → R' ↪ R)
    (henc : ComputableInPolyTime (fun p : Q × R => c.encodeReply p.1 p.2)
      (encProd qEnc rEnc) encBits)
    (he : ComputableInPolyTime e q'Enc qEnc)
    (hreply : ComputableInPolyTime (fun p : Q' × R' => reply p.1 p.2)
      (encProd q'Enc r'Enc) rEnc) :
    ComputableInPolyTime (fun p : Q' × R' => (c.comap e reply).encodeReply p.1 p.2)
      (encProd q'Enc r'Enc) encBits :=
  ComputableInPolyTime.comp' henc ((he.comp (ComputableInPolyTime.fst q'Enc r'Enc)).prod hreply)

end CodecPolyTime

end Cslib.OracleCodec

/-! ### Bounded oracle loops and default-free `OracleCodec` lifting -/

namespace Cslib.Probability

section BoundedLoops

variable {Operation α β σ Item Acc Result : Type} [DecidableEq Operation]
  {input : α ↪ List Bool} {output : β ↪ List Bool} {item : Item ↪ List Bool}
  {element : Item ↪ List Bool} {resEnc : Result ↪ List Bool} {accEnc : Acc ↪ List Bool}
  {stateEncoding : σ ↪ List Bool}

private theorem replicate_eq_iterate_snoc {Query : Type} {spec : OracleSpec.{0, 0} Query}
    (count : ℕ) (program : OracleComp spec α) :
    OracleComp.replicate count program =
      OracleComp.iterate count (fun xs => (fun x => xs ++ [x]) <$> program) [] := by
  induction count with
  | zero => rfl
  | succ count ih => rw [OracleComp.replicate_snoc, OracleComp.iterate_succ, ih]

/-- Collect an efficiently computed number of sequential runs of a strict oracle-PPT program
without requiring an external output-length bound: `IsOraclePPTOn.length_le` bounds every
supported encoded result uniformly across all external oracles. -/
theorem IsOraclePPTOn.replicate
    {program : α → FunctionOracleComp Operation β} {count : α → ℕ}
    (hprogram : IsOraclePPTOn input output program)
    (hcount : ComputableInPolyTime count input encUnary) :
    IsOraclePPTOn input (encList output)
      (fun a => OracleComp.replicate (count a) (program a)) := by
  have : Finite Operation := hprogram.finite_operations
  obtain ⟨c, d, hlen⟩ := hprogram.length_le
  have hstep : IsOraclePPTOn (encProd input (encList output)) (encList output)
      (fun p : α × List β => (fun x => p.2 ++ [x]) <$> program p.1) := by realize_ppt
  have hpoly : PolyBounded (fun a => (input a).length)
      (fun a => 2 * (c * ((input a).length + 1) ^ d) + 2) := by growth_poly
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (step := fun a xs => (fun x => xs ++ [x]) <$> program a)
    hcount (ComputableInPolyTime.const []) hstep hpoly fun a xs next hnext => by
      supp_cases hnext with ⟨r, hr, rfl⟩
      obtain ⟨State, oracle, s, s', hmem⟩ :=
        (ProbOracleComp.mem_support_iff_exists (hne := fun _ => ⟨[]⟩)).mp hr
      rw [← ProbOracleComp.runWith_eq_run_interpret] at hmem
      have hrlen := hlen a State oracle s s' r hmem
      enc_len [encList_append, List.append_nil]
  exact hloop.of_eq fun a => (replicate_eq_iterate_snoc (count a) (program a)).symm

/-- Repeated Boolean oracle runs encoded directly as a raw bit string `encBits`. -/
theorem IsOraclePPTOn.replicate_bool
    {program : α → FunctionOracleComp Operation Bool} {count : α → ℕ}
    (hprogram : IsOraclePPTOn input encBool program)
    (hcount : ComputableInPolyTime count input encUnary) :
    IsOraclePPTOn input encBits
      (fun a => OracleComp.replicate (count a) (program a)) := by
  simpa only [id_map'] using (hprogram.replicate hcount).map ComputableInPolyTime.listToBits

private def mapMWithStep (fallback : Item)
    (program : Item → FunctionOracleComp Operation Result) (state : List Item × List Result) :
    FunctionOracleComp Operation (List Item × List Result) :=
  (fun result => (state.1.tail, state.2 ++ [result])) <$> program (state.1.headD fallback)

omit [DecidableEq Operation] in
private theorem iterate_mapMWithStep (fallback : Item)
    (program : Item → FunctionOracleComp Operation Result) (xs : List Item) (acc : List Result) :
    Prod.snd <$> OracleComp.iterate xs.length (mapMWithStep fallback program) (xs, acc) =
      (acc ++ ·) <$> xs.mapM program := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.length_nil, OracleComp.iterate_zero, List.mapM_nil, List.append_nil, map_pure]
  | cons x xs ih =>
    simp only [List.length_cons, OracleComp.iterate_succ_bind, mapMWithStep, List.headD_cons,
      List.tail_cons, List.mapM_cons, map_bind, bind_map_left, ih, List.append_assoc,
      List.singleton_append, Functor.map_map, bind_pure_comp]

private theorem computableInPolyTime_headD (enc : Item ↪ List Bool) (fallback : Item) :
    ComputableInPolyTime (fun xs : List Item => xs.headD fallback) (encList enc) enc := by
  have heq : (fun xs : List Item => xs.headD fallback) = fun xs => xs.getD 0 fallback := by
    funext xs
    cases xs <;> rfl
  rw [heq]
  exact ComputableInPolyTime.listGetDWithInput ComputableInPolyTime.id'
    (ComputableInPolyTime.const 0) fallback

/-- Traverse an efficiently computed list with a strict oracle-PPT program capturing the input,
requiring neither an explicit output-length bound nor a fallback element. -/
theorem IsOraclePPTOn.mapMWith
    {list : α → List Item} {program : α → Item → FunctionOracleComp Operation Result}
    (hlist : ComputableInPolyTime list input (encList item))
    (hprogram : IsOraclePPTOn (encProd input item) resEnc (fun p => program p.1 p.2)) :
    IsOraclePPTOn input (encList resEnc) (fun a => (list a).mapM (program a)) := by
  have : Finite Operation := hprogram.finite_operations
  rcases isEmpty_or_nonempty Item with _ | ⟨⟨fallback⟩⟩
  · refine (ComputableInPolyTime.const ([] : List Result)).isOraclePPTOn.of_eq fun a => ?_
    cases list a with | nil => rfl | cons x _ => exact isEmptyElim x
  · obtain ⟨c, d, hlen⟩ := hprogram.length_le
    let encState := encProd (encList item) (encList resEnc)
    have hhead : ComputableInPolyTime (fun ⟨a, rem, _⟩ => (a, rem.headD fallback))
        (encProd input encState) (encProd input item) :=
      (ComputableInPolyTime.fst input encState).prod
        ((computableInPolyTime_headD item fallback).comp (by realize_ppt))
    have hstep : IsOraclePPTOn (encProd input encState) encState
        (fun p : α × List Item × List Result => mapMWithStep fallback (program p.1) p.2) :=
      (hprogram.preprocess hhead).map_with
        (f := fun (⟨_, rem, acc⟩ : α × List Item × List Result) res => (rem.tail, acc ++ [res]))
        (by realize_ppt)
    let B (a : α) : ℕ := c * (2 * (input a).length + (encList item (list a)).length + 2) ^ d
    let inv (a : α) (i : ℕ) (st : List Item × List Result) : Prop :=
      st.1 = (list a).drop i ∧ (encList resEnc st.2).length ≤ i * (2 * B a + 2)
    let size (a : α) : ℕ :=
      2 * (encList item (list a)).length + 1 + (list a).length * (2 * B a + 2)
    have hsize : PolyBounded (fun a => (input a).length) size := by
      have hlistPoly := hlist.polyBounded_length
      have hlenPoly := hlistPoly.mono fun a => length_le_length_encList item (list a)
      dsimp only [size, B]
      growth_poly
    have hloop := (IsOraclePPTOn.iterateWith_spec (count := fun a => (list a).length)
      (step := fun a => mapMWithStep fallback (program a))
      (hcount := by realize_ppt) (hinitial := hlist.prod (ComputableInPolyTime.const []))
      hstep inv (fun a => ⟨rfl, by simp only [encList_nil, List.length_nil, Nat.zero_mul, le_rfl]⟩)
      (fun a i ⟨rem, acc⟩ hi ⟨hrem, haccLen⟩ next hnext => by
        dsimp only at hrem haccLen
        simp only [mapMWithStep, hrem, List.drop_eq_getElem_cons hi, List.headD_cons,
          List.tail_cons] at hnext
        supp_cases hnext with ⟨r, hr, rfl⟩
        obtain ⟨State, oracle, s, s', hrun⟩ :=
          (ProbOracleComp.mem_support_iff_exists (hne := fun _ => ⟨[]⟩)).mp hr
        rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
        have hxlen := length_le_encList_of_mem item (List.getElem_mem hi)
        have hrB : (resEnc r).length ≤ B a :=
          (hlen (a, (list a)[i]) State oracle s s' r hrun).trans
            (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by enc_len) d))
        refine ⟨rfl, ?_⟩
        have hmul : (i + 1) * (2 * B a + 2) = i * (2 * B a + 2) + (2 * B a + 2) := Nat.succ_mul _ _
        enc_len [encList_append, List.append_nil])
      hsize fun a i ⟨rem, acc⟩ hi ⟨hrem, haccLen⟩ => by
        have hdrop : (encList item ((list a).drop i)).length ≤ (encList item (list a)).length := by
          have h := congrArg (fun l => (encList item l).length) (List.take_append_drop i (list a))
          enc_len [← h, encList_append]
        have hmul : i * (2 * B a + 2) ≤ (list a).length * (2 * B a + 2) := Nat.mul_le_mul_right _ hi
        dsimp only [encState, size] at hrem haccLen ⊢
        rw [hrem]
        enc_len).1
    exact (hloop.map (ComputableInPolyTime.snd (encList item) (encList resEnc))).of_eq fun a => by
      simp only [iterate_mapMWithStep, List.nil_append, id_map']

/-- Bounded adaptive oracle iteration over a finite state space requires no growth bound. -/
theorem IsOraclePPTOn.iterateWith_of_finite [Finite σ]
    {initial : α → σ} {count : α → ℕ} {step : α → σ → FunctionOracleComp Operation σ}
    (hcount : ComputableInPolyTime count input encUnary)
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (hstep : IsOraclePPTOn (encProd input stateEncoding) stateEncoding (fun p => step p.1 p.2)) :
    IsOraclePPTOn input stateEncoding
      (fun a => OracleComp.iterate (count a) (step a) (initial a)) := by
  let _ : Fintype σ := Fintype.ofFinite σ
  exact (IsOraclePPTOn.iterateWith_spec hcount hinitial hstep
    (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (size := fun _ => Finset.univ.sup fun s : σ => (stateEncoding s).length)
    (PolyBounded.const _) fun _ _ s _ _ =>
      Finset.le_sup (f := fun s : σ => (stateEncoding s).length) (Finset.mem_univ s)).1

private def foldlMWithStep (fallback : Item)
    (step : Acc → Item → FunctionOracleComp Operation Acc) (state : List Item × Acc) :
    FunctionOracleComp Operation (List Item × Acc) :=
  (fun next => (state.1.tail, next)) <$> step state.2 (state.1.headD fallback)

omit [DecidableEq Operation] in
private theorem iterate_foldlMWithStep (fallback : Item)
    (step : Acc → Item → FunctionOracleComp Operation Acc) (xs : List Item) (acc : Acc) :
    Prod.snd <$> OracleComp.iterate xs.length (foldlMWithStep fallback step) (xs, acc) =
      xs.foldlM step acc := by
  induction xs generalizing acc with
  | nil => simp only [List.length_nil, OracleComp.iterate_zero, List.foldlM_nil, map_pure]
  | cons x rest ih =>
    simp only [List.length_cons, OracleComp.iterate_succ_bind, foldlMWithStep, List.headD_cons,
      List.tail_cons, List.foldlM_cons, map_bind, bind_map_left, ih]

/-- The input of a captured-input fold step: the outer input, then the accumulator, then the
current item. Each `encProd` frames its first part, so this is
`encProd input (encProd accEnc element)`. -/
abbrev encFoldStepInput {α Acc Item : Type} (input : α ↪ List Bool)
    (accEnc : Acc ↪ List Bool) (element : Item ↪ List Bool) :
    α × Acc × Item ↪ List Bool :=
  encProd input (encProd accEnc element)

/-- Captured-input oracle `List.foldlM` with input-dependent polynomial state growth and no
caller-supplied fallback element. -/
theorem IsOraclePPTOn.foldlMWith_of_bounded_growth
    {list : α → List Item} {initial : α → Acc}
    {step : α → Acc → Item → FunctionOracleComp Operation Acc} {growth : α → ℕ}
    (hlist : ComputableInPolyTime list input (encList element))
    (hinitial : ComputableInPolyTime initial input accEnc)
    (hstep : IsOraclePPTOn (encFoldStepInput input accEnc element) accEnc
      (fun ⟨a, acc, x⟩ => step a acc x))
    (hpoly : PolyBounded (fun a => (input a).length) growth)
    (hgrowth : ∀ a acc item, ∀ next ∈ OracleComp.support (step a acc item),
      (accEnc next).length ≤ (accEnc acc).length + growth a) :
    IsOraclePPTOn input accEnc (fun a => (list a).foldlM (step a) (initial a)) := by
  have : Finite Operation := hstep.finite_operations
  rcases isEmpty_or_nonempty Item with _ | ⟨⟨fallback⟩⟩
  · refine hinitial.isOraclePPTOn.of_eq fun a => ?_
    cases list a with | nil => rfl | cons x _ => exact isEmptyElim x
  · let encState := encProd (encList element) accEnc
    have hprep : ComputableInPolyTime (fun ⟨a, rem, acc⟩ => (a, acc, rem.headD fallback))
        (encProd input encState) (encFoldStepInput input accEnc element) :=
      (ComputableInPolyTime.fst input encState).prod
        ((by realize_ppt : ComputableInPolyTime (fun p : α × List Item × Acc => p.2.2)
            (encProd input encState) accEnc).prod
          ((computableInPolyTime_headD element fallback).comp (by realize_ppt)))
    have hloopStep : IsOraclePPTOn (encProd input encState) encState
        (fun p : α × List Item × Acc => foldlMWithStep fallback (step p.1) p.2) :=
      (hstep.preprocess hprep).map_with
        (f := fun (⟨_, rem, _⟩ : α × List Item × Acc) next => (rem.tail, next)) (by realize_ppt)
    have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
      (count := fun a => (list a).length) (step := fun a => foldlMWithStep fallback (step a))
      (hcount := by realize_ppt) (hinitial := hlist.prod hinitial)
      hloopStep hpoly fun a ⟨items, acc⟩ next hnext => by
        supp_cases hnext [foldlMWithStep] with ⟨nextAcc, hnextAcc, rfl⟩
        have htail : (encList element items.tail).length ≤ (encList element items).length := by
          cases items with | nil => exact le_rfl | cons _ _ => enc_len [List.tail_cons]
        have hacc := hgrowth a acc (items.headD fallback) nextAcc hnextAcc
        enc_len
    exact (hloop.map (ComputableInPolyTime.snd (encList element) accEnc)).of_eq fun a =>
      iterate_foldlMWithStep fallback (step a) (list a) (initial a)

/-- Captured-input oracle `List.foldlM` over a finite accumulator requires no growth bound or
fallback element. -/
theorem IsOraclePPTOn.foldlMWith_of_finite [Finite Acc]
    {list : α → List Item} {initial : α → Acc}
    {step : α → Acc → Item → FunctionOracleComp Operation Acc}
    (hlist : ComputableInPolyTime list input (encList element))
    (hinitial : ComputableInPolyTime initial input accEnc)
    (hstep : IsOraclePPTOn (encFoldStepInput input accEnc element) accEnc
      (fun ⟨a, acc, x⟩ => step a acc x)) :
    IsOraclePPTOn input accEnc (fun a => (list a).foldlM (step a) (initial a)) := by
  let _ : Fintype Acc := Fintype.ofFinite Acc
  refine IsOraclePPTOn.foldlMWith_of_bounded_growth hlist hinitial hstep
    (growth := fun _ => Finset.univ.sup fun s : Acc => (accEnc s).length)
    (PolyBounded.const _) fun _ _ _ next _ =>
      (Finset.le_sup (f := fun s : Acc => (accEnc s).length) (Finset.mem_univ next)).trans
        (Nat.le_add_left _ _)

/-- Bounded oracle `Fin.foldlM` with input-dependent polynomial state growth. -/
theorem IsOraclePPTOn.finFoldlM_of_bounded_growth (n : ℕ)
    {indexEnc : Fin n ↪ List Bool} {initial : α → Acc}
    {step : α → Acc → Fin n → FunctionOracleComp Operation Acc} {growth : α → ℕ}
    (hinitial : ComputableInPolyTime initial input accEnc)
    (hstep : IsOraclePPTOn (encFoldStepInput input accEnc indexEnc) accEnc
      (fun ⟨a, acc, i⟩ => step a acc i))
    (hpoly : PolyBounded (fun a => (input a).length) growth)
    (hgrowth : ∀ a acc i, ∀ next ∈ OracleComp.support (step a acc i),
      (accEnc next).length ≤ (accEnc acc).length + growth a) :
    IsOraclePPTOn input accEnc (fun a => Fin.foldlM n (step a) (initial a)) :=
  (IsOraclePPTOn.foldlMWith_of_bounded_growth
    (ComputableInPolyTime.const (encOut := encList indexEnc) (List.finRange n))
    hinitial hstep hpoly hgrowth).of_eq fun a =>
      (Fin.foldlM_eq_foldlM_finRange (step a) (initial a)).symm

/-- Bounded oracle `Fin.foldlM` over a finite accumulator requires no growth bound. -/
theorem IsOraclePPTOn.finFoldlM_of_finite [Finite Acc] (n : ℕ)
    {indexEnc : Fin n ↪ List Bool} {initial : α → Acc}
    {step : α → Acc → Fin n → FunctionOracleComp Operation Acc}
    (hinitial : ComputableInPolyTime initial input accEnc)
    (hstep : IsOraclePPTOn (encFoldStepInput input accEnc indexEnc) accEnc
      (fun ⟨a, acc, i⟩ => step a acc i)) :
    IsOraclePPTOn input accEnc (fun a => Fin.foldlM n (step a) (initial a)) :=
  (IsOraclePPTOn.foldlMWith_of_finite
    (ComputableInPolyTime.const (encOut := encList indexEnc) (List.finRange n))
    hinitial hstep).of_eq fun a =>
      (Fin.foldlM_eq_foldlM_finRange (step a) (initial a)).symm

end BoundedLoops

section FunctionOracle

variable {Op External Q R α β Caller State : Type}
  {source : α ↪ List Bool} {input : Caller ↪ List Bool} {output : β ↪ List Bool}
  {opEncoding : Op ↪ List Bool} {queryEncoding : Q ↪ List Bool}
  {replyEncoding : R ↪ List Bool} {stateEncoding : State ↪ List Bool}
  (c : OracleCodec Op Q fun _ => R)
  (hdecode : ComputableInPolyTime c.decodeQuery
    (encProd opEncoding encBits) (encSilentOption queryEncoding))
  (hencodeReply : ComputableInPolyTime (fun p : Q × R => c.encodeReply p.1 p.2)
    (encProd queryEncoding replyEncoding) encBits)

include hdecode hencodeReply

/-- The input of a stateful typed oracle handler: the caller's input, then the decoded query,
then the handler's state. Each `encProd` frames its first part, so this is
`encProd input (encProd queryEncoding stateEncoding)`. -/
abbrev encTypedHandlerCall {Caller Q State : Type} (input : Caller ↪ List Bool)
    (queryEncoding : Q ↪ List Bool) (stateEncoding : State ↪ List Bool) :
    Caller × Q × State ↪ List Bool :=
  encProd input (encProd queryEncoding stateEncoding)

/-- Default-free open stateful lifting of a typed oracle handler through
`OracleCodec.functionOracle`, handling empty query types without a dummy fallback query. -/
theorem IsOraclePPTOn.functionOracle_open [DecidableEq External]
    {typed : Caller → Q → StateT State (FunctionOracleComp External) R}
    (htyped : IsOraclePPTOn (encTypedHandlerCall input queryEncoding stateEncoding)
      (encProd replyEncoding stateEncoding) (fun ⟨caller, q, state⟩ => typed caller q state)) :
    IsOraclePPTOn (encHandlerCall input opEncoding stateEncoding) (encProd encBits stateEncoding)
      (fun ⟨caller, request, state⟩ => c.functionOracle (typed caller) request state) := by
  have : Finite External := htyped.finite_operations
  rcases isEmpty_or_nonempty Q with _ | ⟨⟨q₀⟩⟩
  · refine ((ComputableInPolyTime.const ([] : List Bool)).prod
        ((ComputableInPolyTime.snd (encProd opEncoding encBits) stateEncoding).comp
          (ComputableInPolyTime.snd input _))).isOraclePPTOn.of_eq ?_
    rintro ⟨caller, request, state⟩
    dsimp only [OracleCodec.functionOracle]
    cases c.decodeQuery request with | none => rfl | some q => exact isEmptyElim q
  · exact IsOraclePPTOn.functionOracle_state c q₀ hdecode hencodeReply htyped

/-- Default-free open stateless lifting of a typed oracle handler through
`OracleCodec.functionOracle`. -/
theorem IsOraclePPTOn.functionOracle_stateless [DecidableEq External]
    {typed : Caller → Q → FunctionOracleComp External R}
    (htyped : IsOraclePPTOn (encProd input queryEncoding) replyEncoding
      (fun p => typed p.1 p.2)) :
    IsOraclePPTOn (encStatelessHandlerCall input opEncoding) encBits
      (fun p => c.functionOracle (typed p.1) p.2) := by
  have : Finite External := htyped.finite_operations
  refine (IsOraclePPTOn.optionElim
    (opt := fun p : Caller × Op × List Bool => c.decodeQuery p.2)
    (onNone := fun _ => pure []) (onSome := fun p q => c.encodeReply q <$> typed p.1 q)
    (hdecode.comp (ComputableInPolyTime.snd input _))
    (ComputableInPolyTime.const ([] : List Bool)).isOraclePPTOn ?_).of_eq ?_
  · have hprep : ComputableInPolyTime (fun p : (Caller × Op × List Bool) × Q => (p.1.1, p.2))
        (encProd (encStatelessHandlerCall input opEncoding) queryEncoding)
        (encProd input queryEncoding) :=
      ((ComputableInPolyTime.fst input _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)
    exact (htyped.preprocess hprep).map_with
      (f := fun (p : (Caller × Op × List Bool) × Q) r => c.encodeReply p.2 r)
      (hencodeReply.comp (((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
  · rintro ⟨caller, request⟩
    dsimp only [OracleCodec.functionOracle]
    cases c.decodeQuery request <;> rfl

/-- Default-free closed stateful lifting of a typed `ProbComp` handler through
`OracleCodec.functionOracle`. -/
theorem IsPPTOn.functionOracle_state
    {typed : Caller → Q → StateT State ProbComp R}
    (htyped : IsPPTOn (encTypedHandlerCall input queryEncoding stateEncoding)
      (encProd replyEncoding stateEncoding) (fun ⟨caller, q, state⟩ => typed caller q state)) :
    IsPPTOn (encHandlerCall input opEncoding stateEncoding) (encProd encBits stateEncoding)
      (fun ⟨caller, request, state⟩ => c.functionOracle (typed caller) request state) := by
  have hopen := IsOraclePPTOn.functionOracle_open (External := Empty) c hdecode hencodeReply
    (typed := fun caller q state => ProbOracleComp.sample (typed caller q state))
    htyped.isOraclePPTOn
  refine IsOraclePPTOn.isPPTOn (hopen.of_eq ?_)
  rintro ⟨caller, request, state⟩
  dsimp only [OracleCodec.functionOracle]
  cases c.decodeQuery request with
  | none => rfl
  | some q =>
    change ((c.encodeReply q <$> (fun s => ProbOracleComp.sample (typed caller q s)) :
        StateT State (FunctionOracleComp Empty) (List Bool)).run state) =
      ProbOracleComp.sample ((c.encodeReply q <$> typed caller q).run state)
    rw [StateT.run_map, StateT.run_map, ProbOracleComp.sample_map]
    rfl

/-- Default-free closed stateless lifting of a typed `ProbComp` handler through
`OracleCodec.functionOracle`. -/
theorem IsPPTOn.functionOracle_stateless
    {typed : Caller → Q → ProbComp R}
    (htyped : IsPPTOn (encProd input queryEncoding) replyEncoding (fun p => typed p.1 p.2)) :
    IsPPTOn (encStatelessHandlerCall input opEncoding) encBits
      (fun p => c.functionOracle (typed p.1) p.2) := by
  have hopen := IsOraclePPTOn.functionOracle_stateless (External := Empty) c hdecode hencodeReply
    (typed := fun caller q => ProbOracleComp.sample (typed caller q)) htyped.isOraclePPTOn
  refine IsOraclePPTOn.isPPTOn (hopen.of_eq ?_)
  rintro ⟨caller, request⟩
  dsimp only [OracleCodec.functionOracle]
  cases c.decodeQuery request with
  | none => rfl
  | some q => exact (ProbOracleComp.sample_map _ _).symm

end FunctionOracle

end Cslib.Probability

/-! ### Internal `StateT`, `OracleCodec`, and `IsPPTOn` normalization helpers -/

namespace Cslib.Tactic.RealizeOraclePPT.Internal

section Helpers

variable {σ α β γ Op Q : Type} {m : Type → Type} {spec : OracleSpec Q}

/-- Internal helper lifting pointwise program equality to `IsPPTOn`. -/
theorem isPPTOn_of_eq {input : α ↪ List Bool} {output : β ↪ List Bool}
    {f g : α → ProbComp β} (hf : IsPPTOn input output f) (h : ∀ a, f a = g a) :
    IsPPTOn input output g :=
  hf.congr fun a => congrArg ProbComp.eval (h a)

/-- Internal helper pushing `StateT.run` through `liftM`. -/
theorem stateT_run_liftM [Monad m] (x : m α) (s : σ) :
    (liftM x : StateT σ m α).run s = x >>= fun a => pure (a, s) := rfl

/-- Internal helper pushing `StateT.run` through `MonadLift.monadLift`. -/
theorem stateT_run_monadLift [Monad m] (x : m α) (s : σ) :
    (MonadLift.monadLift x : StateT σ m α).run s = x >>= fun a => pure (a, s) := rfl

/-- Internal helper pushing `StateT.run` through `ite`. -/
theorem stateT_run_ite (p : Prop) [Decidable p] (t e : StateT σ m α) (s : σ) :
    (if p then t else e).run s = if p then t.run s else e.run s := by split <;> rfl

/-- Internal helper pushing `StateT.run` through `dite`. -/
theorem stateT_run_dite (p : Prop) [Decidable p] (t : p → StateT σ m α) (e : ¬ p → StateT σ m α)
    (s : σ) : (if h : p then t h else e h).run s = if h : p then (t h).run s else (e h).run s := by
  split <;> rfl

/-- Internal helper pushing `StateT.run` through `cond`. -/
theorem stateT_run_cond (b : Bool) (t e : StateT σ m α) (s : σ) :
    (cond b t e).run s = cond b (t.run s) (e.run s) := by cases b <;> rfl

/-- Internal helper pushing `StateT.run` through `Option.elim`. -/
theorem stateT_run_optionElim (o : Option β) (n : StateT σ m α) (f : β → StateT σ m α) (s : σ) :
    (o.elim n f).run s = o.elim (n.run s) (fun b => (f b).run s) := by cases o <;> rfl

/-- Internal helper pushing `StateT.run` through `Sum.elim`. -/
theorem stateT_run_sumElim (x : β ⊕ γ) (l : β → StateT σ m α) (r : γ → StateT σ m α) (s : σ) :
    (x.elim l r).run s = x.elim (fun b => (l b).run s) (fun c => (r c).run s) := by cases x <;> rfl

variable (c : OracleCodec Op Q spec) (replyCap : Q → ℕ)
  (decodeReply : (q : Q) → List Bool → spec q)

/-- Internal helper pushing `OracleCodec.toWord` through `ite`. -/
theorem toWord_ite (p : Prop) [Decidable p] (t e : ProbOracleComp spec α) :
    c.toWord replyCap decodeReply (if p then t else e) =
      if p then c.toWord replyCap decodeReply t else c.toWord replyCap decodeReply e := by
  split <;> rfl

/-- Internal helper pushing `OracleCodec.toWord` through `Option.elim`. -/
theorem toWord_optionElim (o : Option β) (n : ProbOracleComp spec α)
    (f : β → ProbOracleComp spec α) :
    c.toWord replyCap decodeReply (o.elim n f) =
      o.elim (c.toWord replyCap decodeReply n) (fun b => c.toWord replyCap decodeReply (f b)) := by
  cases o <;> rfl

/-- Internal helper pushing `OracleCodec.toWord` through `Sum.elim`. -/
theorem toWord_sumElim (x : β ⊕ γ) (l : β → ProbOracleComp spec α)
    (r : γ → ProbOracleComp spec α) :
    c.toWord replyCap decodeReply (x.elim l r) =
      x.elim (fun b => c.toWord replyCap decodeReply (l b))
        (fun d => c.toWord replyCap decodeReply (r d)) := by
  cases x <;> rfl

/-- Internal helper composing `PartialDecoder.decode` with a polynomial-time word producer. -/
theorem partialDecoder_comp {enc : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (D : PartialDecoder enc) {w : γ → List Bool} (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => D.decode (w x)) encIn (encSilentOption enc) :=
  D.computable.comp hw

/-- Internal helper rewriting `(c.adapt p).runState o` via `OracleCodec.interpret_adapt`. -/
theorem runState_adapt (o : (q : Q) → StateT σ ProbComp (spec q))
    (p : FunctionOracleComp Op α) (s : σ) :
    ((c.adapt p).runState o).run s = (p.runState (c.functionOracle o)).run s := by
  rw [ProbOracleComp.runState, ProbOracleComp.runState, c.interpret_adapt]

end Helpers

end Cslib.Tactic.RealizeOraclePPT.Internal

/-! ### `@[oracle_ppt]` scoped registry and `realize_oracle_ppt` meta engine -/

public meta section

namespace Cslib.Tactic.RealizeOraclePPT

open Lean Meta Elab Tactic

/-- One registered `@[oracle_ppt]` lowering rule. -/
structure OraclePPTRule where
  /-- Declaration name of the theorem. -/
  declName : Name
  /-- Canonicalized target predicate (`IsOraclePPTOn`, `IsPPTOn`, or `ComputableInPolyTime`). -/
  pred : Name
  /-- Effective head constant of the program body (unwrapping `StateT.run`), if any. -/
  progHead? : Option Name
  deriving Inhabited, BEq, Repr

/-- Indexed lookup table for `@[oracle_ppt]` rules. -/
structure OraclePPTTable where
  /-- Rules indexed by `(canonicalPred, headConst)`. -/
  byHead : Std.HashMap (Name × Name) (Array OraclePPTRule) := {}
  /-- Fallback rules indexed only by `canonicalPred` (variable-headed conclusions). -/
  wildcard : Std.HashMap Name (Array OraclePPTRule) := {}
  deriving Inhabited

private def OraclePPTTable.insert (tbl : OraclePPTTable) (r : OraclePPTRule) : OraclePPTTable :=
  let pushUnique (arr : Array OraclePPTRule) :=
    if arr.any (·.declName == r.declName) then arr else arr.push r
  match r.progHead? with
  | some h =>
    let k := (r.pred, h)
    { tbl with byHead := tbl.byHead.insert k (pushUnique (tbl.byHead.getD k #[])) }
  | none =>
    { tbl with wildcard := tbl.wildcard.insert r.pred (pushUnique (tbl.wildcard.getD r.pred #[])) }

/-- Scoped persistent extension holding theorems tagged with `@[oracle_ppt]`. -/
initialize oraclePptExt : SimpleScopedEnvExtension OraclePPTRule OraclePPTTable ←
  registerSimpleScopedEnvExtension { addEntry := OraclePPTTable.insert, initial := {} }

/-- Flatten one irrefutable match step on `Prod` or any single-constructor non-dependent
structure (`enc_structure`, `dec_structure`, etc.). -/
private def structMatchStep? (e : Expr) : MetaM (Option Simp.Result) := do
  let e := e.consumeMData; let env ← getEnv
  if let some (.str structName "casesOn") := e.getAppFn.constName? then
    if isStructure env structName then
      let numParams := match env.find? structName with
        | some (.inductInfo ind) => ind.numParams | _ => 0
      let args := e.getAppArgs
      if args.size == numParams + 3 then
        if ← lambdaTelescope args[numParams]! fun xs b =>
            pure (xs.size == 1 && !b.containsFVar xs[0]!.fvarId!) then
          let projs? ← (getStructureInfo env structName).fieldNames.mapM fun f =>
            observing? (mkProjection args[numParams + 1]! f)
          if projs?.all Option.isSome then
            let rhs := (mkAppN args[numParams + 2]! (projs?.filterMap id)).headBeta
            if ← withNewMCtxDepth (isDefEq e rhs) then return some { expr := rhs, proof? := none }
  let some m ← matchMatcherApp? e | return none
  unless m.discrs.size ≥ 1 && m.alts.size == 1 && m.remaining.isEmpty do return none
  unless ← lambdaTelescope m.motive fun xs b =>
      pure (!xs.any fun x => b.containsFVar x.fvarId!) do return none
  let mut changed := false; let mut newDiscrs := #[]
  for d in m.discrs do
    let dTy ← whnfR (← inferType d)
    if let some structName := dTy.getAppFn.constName? then
      if isStructure env structName && !(← isProp dTy) then
        let vals? ← (getStructureFields env structName).mapM fun f => observing? (mkProjection d f)
        if vals?.all Option.isSome then
          let ctor := getStructureCtor env structName
          let ctorApp := mkAppN (mkConst ctor.name dTy.getAppFn.constLevels!)
            (dTy.getAppArgs ++ vals?.filterMap id)
          if ← withNewMCtxDepth (isDefEq d ctorApp) then
            newDiscrs := newDiscrs.push ctorApp; changed := true; continue
    newDiscrs := newDiscrs.push d
  unless changed do return none
  if let .reduced res ← reduceMatcher? { m with discrs := newDiscrs }.toExpr then
    let rhs := res.headBeta
    if ← withNewMCtxDepth (isDefEq e rhs) then return some { expr := rhs, proof? := none }
  return none

private def flattenStructMatches (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let hasMatch := (e.find? fun
    | .const (.str s "casesOn") _ => isStructure env s
    | .const (.str _ s) _ => s.startsWith "match_"
    | _ => false).isSome
  unless hasMatch do return e
  let cfg : Simp.Config :=
    { Simp.neutralConfig with dsimp := false, zetaHave := false, letToHave := true }
  let (res, _) ← Simp.main e (← Simp.mkContext (config := cfg))
    (methods := { pre := fun s => return match ← structMatchStep? s with
      | some r => .visit r | none => .continue })
  return res.expr

/-- Strip `StateT.run` wrappers and metadata to find the effective program head constant. -/
private partial def effectiveHead? (body : Expr) : MetaM (Option Name) := do
  let body := body.consumeMData
  if body.isAppOfArity ``StateT.run 5 then return ← effectiveHead? body.getAppArgs[3]!
  match body with
  | .proj structName idx _ =>
    let fields := getStructureFields (← getEnv) structName
    if h : idx < fields.size then return some (structName ++ fields[idx])
    return none
  | _ => return body.getAppFn.constName?

private def parseRuleConclusion? (concl : Expr) : MetaM (Option (Name × Expr)) := do
  let c := (← whnfR concl).consumeMData
  if c.isAppOfArity ``IsOraclePPTOn 7 then return some (``IsOraclePPTOn, c.getAppArgs[6]!)
  if c.isAppOfArity ``IsOraclePPT 5 then return some (``IsOraclePPTOn, c.getAppArgs[4]!)
  if c.isAppOfArity ``IsPPTOn 5 then return some (``IsPPTOn, c.getAppArgs[4]!)
  if c.isAppOfArity ``IsPPT 3 then return some (``IsPPTOn, c.getAppArgs[2]!)
  if c.isAppOfArity ``ComputableInPolyTime 5 then
    return some (``ComputableInPolyTime, c.getAppArgs[2]!)
  return none

/-- Register a theorem as an oracle-PPT lowering rule for `realize_oracle_ppt`.
The theorem must conclude `IsOraclePPTOn`, `IsOraclePPT`, `IsPPTOn`, `IsPPT`, or
`ComputableInPolyTime` (optionally under universal binders). Respects `local`, `scoped`, and
global attribute modifiers. -/
syntax (name := oraclePptAttr) "oracle_ppt" : attr

initialize registerBuiltinAttribute {
  name := `oraclePptAttr
  descr := "registers a certificate lemma for the `realize_oracle_ppt` tactic"
  applicationTime := .afterTypeChecking
  add := fun declName stx kind => do
    unless stx.isOfKind ``oraclePptAttr do throwUnsupportedSyntax
    let rule ← withoutExporting do
      MetaM.run' do
        let info ← getConstInfo declName
        forallTelescope info.type fun _ concl => do
          let some (pred, prog) ← parseRuleConclusion? concl
            | throwError "`@[oracle_ppt]`: `{.ofConstName declName}` must conclude \
                `IsOraclePPTOn`, `IsOraclePPT`, `IsPPTOn`, `IsPPT`, or `ComputableInPolyTime`, \
                got{indentExpr concl}"
          let prog ← flattenStructMatches (← Core.betaReduce (← etaExpand prog))
          let progHead? ← lambdaTelescope prog fun _ b => effectiveHead? b
          return ({ declName, pred, progHead? } : OraclePPTRule)
    oraclePptExt.add rule kind
}

private def unfoldOracleWrappers (e : Expr) : MetaM Expr :=
  deltaExpand e fun n =>
    n == ``IsOraclePPT || n == ``IsPPT || n == ``encHandlerCall ||
    n == ``encStatelessHandlerCall || n == ``encFoldStepInput || n == ``encTypedHandlerCall

private def normNoZeta (e : Expr) : MetaM Expr := do
  let cfg : Simp.Config :=
    { zeta := false, zetaDelta := false, zetaHave := false, letToHave := true, decide := false }
  let (res, _) ← Simp.main e (← Simp.mkContext (config := cfg))
  return res.expr

private def replaceTargetIfDefEq (goal : MVarId) (t t' : Expr) : MetaM MVarId := do
  if t' != t then
    if ← withNewMCtxDepth (isDefEq t t') then return ← goal.replaceTargetDefEq t'
  return goal

private def solveMVar (recSolve : MVarId → MetaM Unit) (ty : Expr) : MetaM Expr := do
  let mv ← mkFreshExprMVar ty; recSolve mv.mvarId!; instantiateMVars mv

private def mapGoalAndCertHyps (f : Expr → MetaM Expr) : TacticM Unit := withMainContext do
  let mut goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  goal ← replaceTargetIfDefEq goal t (← f t)
  for decl in ← getLCtx do
    if decl.isImplementationDetail || decl.isLet then continue
    let ty ← instantiateMVars decl.type; let ty' ← f ty
    if ty' != ty then
      if ← withNewMCtxDepth (isDefEq ty ty') then goal ← goal.replaceLocalDeclDefEq decl.fvarId ty'
  replaceMainGoal [goal]

private def tryM (act : MetaM Unit) : MetaM Bool := do
  let saved ← saveState
  try act; return true
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    saved.restore; return false

private structure PredSpec where
  pred : Name
  arity : Nat
  progIdx : Nat
  domIdx : Nat
  outTyIdx : Nat
  encInIdx : Nat
  encOutIdx : Nat
  compRule : Name

private def oraclePPTSpec : PredSpec :=
  ⟨``IsOraclePPTOn, 7, 6, 1, 2, 4, 5, ``IsOraclePPTOn.preprocess⟩
private def pptSpec : PredSpec := ⟨``IsPPTOn, 5, 4, 0, 1, 2, 3, ``IsPPTOn.preprocess⟩
private def polyTimeSpec : PredSpec :=
  ⟨``ComputableInPolyTime, 5, 2, 0, 1, 3, 4, ``ComputableInPolyTime.comp'⟩

private def listBoolTy : Expr := mkApp (mkConst ``List [Level.zero]) (mkConst ``Bool)

private partial def mkTupleArgMVar (dom ty : Expr) : MetaM Expr := do
  let ty ← whnfR ty
  if ty.isAppOfArity ``Prod 2 then
    let a ← mkTupleArgMVar dom (ty.getArg! 0)
    let b ← mkTupleArgMVar dom (ty.getArg! 1)
    withLocalDeclD `x dom fun x => do
      mkLambdaFVars #[x] (← mkAppM ``Prod.mk #[mkApp a x, mkApp b x])
  else if ty.isConstOf ``PUnit then
    withLocalDeclD `x dom fun x => mkLambdaFVars #[x] (mkConst ``PUnit.unit ty.constLevels!)
  else mkFreshExprMVar (← mkArrow dom ty)

private def isConstCompWithMVarOut (ty : Expr) : MetaM Bool := do
  let ty := (← whnfR ty).consumeMData
  unless ty.isAppOfArity ``ComputableInPolyTime 5 do return false
  unless (← instantiateMVars ty.getAppArgs[4]!).hasExprMVar do return false
  let prog ← Core.betaReduce (← etaExpand ty.getAppArgs[2]!)
  lambdaTelescope prog fun xs b =>
    pure (xs.size == 1 && !b.consumeMData.containsFVar xs[0]!.fvarId!)

private def hasMVarEncIn (ty : Expr) : MetaM Bool := do
  let ty := (← whnfR (← instantiateMVars ty)).consumeMData
  let idx? := if ty.isAppOfArity ``ComputableInPolyTime 5 then some 3
    else if ty.isAppOfArity ``IsPPTOn 5 then some 2
    else if ty.isAppOfArity ``IsOraclePPTOn 7 then some 4 else none
  match idx? with
  | some i => return (← instantiateMVars ty.getAppArgs[i]!).hasExprMVar
  | none => return false

private def defaultOpEncoding (opTy : Expr) : MetaM Expr := do
  let opTy := (← whnfR (← instantiateMVars opTy)).consumeMData
  if opTy == mkConst ``Unit || opTy == mkConst ``PUnit [Level.one] then return mkConst ``encUnit
  if opTy.isConstOf ``Bool then return mkConst ``encBool
  mkAppOptM ``encFinite #[opTy, ← synthInstance (← mkAppM ``Finite #[opTy])]

private def solveSubgoals (recSolve : MVarId → MetaM Unit) (sgs : List MVarId) : MetaM Unit := do
  for sg in sgs do
    if ← sg.isAssigned then continue
    sg.withContext do
      let ty ← instantiateMVars (← sg.getType)
      if !ty.hasExprMVar then
        if (← isClass? ty).isSome then
          match ← synthInstance? ty with
          | some inst => sg.assign inst
          | none => throwError "realize_oracle_ppt: missing instance{indentExpr ty}"
  let mut encDeferred := #[]; let mut constDeferred := #[]
  let mut polyDeferred := #[]; let mut deferred := #[]
  for sg in sgs do
    if ← sg.isAssigned then continue
    let ty ← sg.withContext do instantiateMVars (← sg.getType)
    if ← sg.withContext do pure ((← isClass? ty).isSome || !(← isProp ty)) then
      let tagStr := match ← sg.getTag with | .str _ s => s | n => n.toString
      if tagStr == "operationEncoding" || tagStr == "opEncoding" ||
          tagStr == "indexEnc" || tagStr == "externalEncoding" then
        if ty.isAppOfArity ``Function.Embedding 2 then
          let _ ← tryM <| sg.withContext do
            let enc ← defaultOpEncoding (ty.getArg! 0)
            if ← isDefEq (← inferType enc) ty then sg.assign enc
      if !(← sg.isAssigned) then deferred := deferred.push sg
    else if ty.isAppOfArity ``PolyBounded 3 && ty.getAppArgs[2]!.hasExprMVar then
      polyDeferred := polyDeferred.push sg
    else if ← sg.withContext (hasMVarEncIn ty) then encDeferred := encDeferred.push sg
    else if ← sg.withContext (isConstCompWithMVarOut ty) then constDeferred := constDeferred.push sg
    else recSolve sg
  for sg in encDeferred ++ constDeferred ++ polyDeferred do
    if !(← sg.isAssigned) then recSolve sg
  for dg in deferred do
    if ← dg.isAssigned then continue
    dg.withContext do
      let ty ← instantiateMVars (← dg.getType)
      if let some inst ← synthInstance? ty then dg.assign inst
      else throwError "realize_oracle_ppt: undetermined parameter{indentExpr ty}"

private def applyCertWithArg (goal : MVarId) (h : Expr) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) : MetaM Unit := do
  let target := (← whnfR (← instantiateMVars (← goal.getType))).consumeMData
  let hty ← flattenStructMatches (← whnfR (← unfoldOracleWrappers (← instantiateMVars
    (← inferType h)))).consumeMData
  unless target.isAppOfArity spec.pred spec.arity && hty.isAppOfArity spec.pred spec.arity do
    throwError "cert arity mismatch"
  if ← withReducible (isDefEq hty target) then goal.assign h; return
  unless ← isDefEq hty.getAppArgs[spec.outTyIdx]! target.getAppArgs[spec.outTyIdx]! do
    throwError "cert out type mismatch"
  unless ← isDefEq hty.getAppArgs[spec.encOutIdx]! target.getAppArgs[spec.encOutIdx]! do
    throwError "cert out encoding mismatch"
  let hty := (← instantiateMVars hty).consumeMData
  let dom := target.getAppArgs[spec.domIdx]!
  let prog ← Core.betaReduce (← etaExpand target.getAppArgs[spec.progIdx]!)
  let certProg ← Core.betaReduce (← etaExpand hty.getAppArgs[spec.progIdx]!)
  let certDom := hty.getAppArgs[spec.domIdx]!
  let arg ← mkTupleArgMVar dom certDom
  let composed ← withLocalDeclD `x dom fun x => mkLambdaFVars #[x] (mkApp certProg (mkApp arg x))
  let stripRun (e : Expr) : MetaM Expr := do
    Core.betaReduce (← deltaExpand e (· == ``StateT.run))
  let lhs ← withReducible (reduce (← stripRun composed))
  let rhs ← stripRun prog
  let hasBitStr (e : Expr) : Bool := (e.find? (·.isConstOf ``OracleCodec.bitString)).isSome
  let defEqOk ← if ← withReducible (isDefEq lhs rhs) then pure true
    else if hasBitStr lhs || hasBitStr rhs then isDefEq lhs rhs else pure false
  unless defEqOk do throwError "cert call mismatch"
  let arg ← instantiateMVars arg
  if arg.hasExprMVar then throwError "cert arg undetermined"
  let argGoalTy ← mkAppOptM ``ComputableInPolyTime
    #[dom, certDom, arg, target.getAppArgs[spec.encInIdx]!, hty.getAppArgs[spec.encInIdx]!]
  if ← withNewMCtxDepth (isDefEq argGoalTy target) then throwError "no progress"
  let argGoal ← solveMVar recSolve argGoalTy
  if argGoal.hasExprMVar && !(← instantiateMVars target).hasExprMVar then
    throwError "cert arg proof has unassigned metavariables"
  let prf ← instantiateMVars (← mkAppM spec.compRule #[h, argGoal])
  if prf.hasExprMVar && !(← instantiateMVars h).hasExprMVar &&
      !(← instantiateMVars target).hasExprMVar then
    throwError "cert proof has unassigned metavariables"
  unless ← isDefEq (← inferType prf) target do throwError "cert result mismatch"
  goal.assign prf

/-- Apply theorem `proof` to `goal`, flattening tuple/structure matchers and wrapper encodings in
the theorem conclusion so unification matches flattened goals. -/
private def applyThmProgFirst (goal : MVarId) (proof : Expr) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) : MetaM Unit := do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let saved ← saveState
  let sgs ←
    try goal.apply proof
    catch ex =>
      if ex.isInterrupt || ex.isRuntime then throw ex
      saved.restore
      let (mvars, _, concl) ← forallMetaTelescope (← instantiateMVars (← inferType proof))
      let concl ← flattenStructMatches (← whnfR (← unfoldOracleWrappers concl)).consumeMData
      unless concl.isAppOfArity spec.pred spec.arity &&
          target.isAppOfArity spec.pred spec.arity do throwError "pred mismatch"
      unless ← isDefEq concl.getAppArgs[spec.progIdx]! target.getAppArgs[spec.progIdx]! do
        throwError "prog mismatch"
      unless ← isDefEq concl target do throwError "concl mismatch"
      let mut sgs : Array MVarId := #[]
      for mv in mvars do
        if !(← mv.mvarId!.isAssigned) then sgs := sgs.push mv.mvarId!
      goal.assign (mkAppN proof mvars)
      pure sgs.toList
  for sg in sgs do
    if ← withNewMCtxDepth (isDefEq (← instantiateMVars (← sg.getType)) target) then
      throwError "no progress"
  solveSubgoals recSolve sgs

private def tryApplyOrPreprocess (goal : MVarId) (mkProof : MetaM Expr) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := do
  if ← tryM do applyThmProgFirst goal (← mkProof) spec recSolve then return true
  tryM do
    let proof ← mkProof
    let (mvars, _, concl) ← forallMetaTelescope (← instantiateMVars (← inferType proof))
    let concl ← unfoldOracleWrappers concl
    unless (← whnfR concl).consumeMData.isAppOfArity spec.pred spec.arity do
      throwError "pred mismatch"
    applyCertWithArg goal (mkAppN proof mvars) spec recSolve
    solveSubgoals recSolve (mvars.toList.map (·.mvarId!))

private def tryLocalCall (goal : MVarId) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity spec.pred spec.arity do return false
  let (head, headName?) ← lambdaTelescope (← Core.betaReduce (← etaExpand
    target.getAppArgs[spec.progIdx]!)) fun _ b => do pure (b.getAppFn, ← effectiveHead? b)
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dty := (← whnfR (← unfoldOracleWrappers
      (← instantiateMVars decl.type).consumeMData)).consumeMData
    unless dty.isAppOfArity spec.pred spec.arity do continue
    let (certHead, certHeadName?) ← lambdaTelescope (← Core.betaReduce (← etaExpand
      dty.getAppArgs[spec.progIdx]!)) fun _ b => do pure (b.getAppFn, ← effectiveHead? b)
    if certHead == head || (headName?.isSome && certHeadName? == headName?) then
      if ← tryM (applyCertWithArg goal decl.toExpr spec recSolve) then return true
  return false

private def tryOraclePPTRules (goal : MVarId) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity spec.pred spec.arity do return false
  let headName? ← lambdaTelescope (← Core.betaReduce (← etaExpand target.getAppArgs[spec.progIdx]!))
    fun _ b => effectiveHead? b
  let tbl := oraclePptExt.getState (← getEnv); let wild := (tbl.wildcard.getD spec.pred #[]).reverse
  let cands := match headName? with
    | some h => (tbl.byHead.getD (spec.pred, h) #[]).reverse ++ wild | none => wild
  for rule in cands do
    if ← tryApplyOrPreprocess goal (mkConstWithFreshMVarLevels rule.declName) spec recSolve then
      return true
  return false

private def tryFunPropHead (goal : MVarId) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity spec.pred spec.arity do return false
  let body ← lambdaTelescope (← Core.betaReduce (← etaExpand target.getAppArgs[spec.progIdx]!))
    fun _ b => pure b.consumeMData
  let some headName ← effectiveHead? body | return false
  if #[``Prod.mk, ``Prod.fst, ``Prod.snd, ``ite, ``Option.elim, ``Sum.elim,
       ``Bind.bind, ``Functor.map, ``Pure.pure].contains headName then return false
  for thm in ← Mathlib.Meta.FunProp.getTheoremsForFunction headName spec.pred do
    if ← tryApplyOrPreprocess goal thm.getProof spec recSolve then return true
  return false

private partial def countFVarUpTo2 (fv : FVarId) (e : Expr) (acc : Nat := 0) : Nat :=
  if acc ≥ 2 || !e.hasFVar then acc else match e with
  | .fvar id => if id == fv then acc + 1 else acc
  | .app f a => countFVarUpTo2 fv a (countFVarUpTo2 fv f acc)
  | .lam _ d b _ | .forallE _ d b _ => countFVarUpTo2 fv b (countFVarUpTo2 fv d acc)
  | .letE _ t v b _ => countFVarUpTo2 fv b (countFVarUpTo2 fv v (countFVarUpTo2 fv t acc))
  | .mdata _ b | .proj _ _ b => countFVarUpTo2 fv b acc
  | _ => acc

private partial def headBetaMData (e : Expr) : Expr :=
  let e := e.consumeMData
  match e with
  | .app f a =>
    let f' := headBetaMData f
    if f'.isLambda then headBetaMData (mkApp f' a).headBeta
    else if f' != f then mkApp f' a else e
  | _ => e

private def isProjOf (x : FVarId) : Expr → Bool
  | .fvar fv => fv == x | .mdata _ b | .proj _ _ b => isProjOf x b
  | .app f a => (f.isAppOf ``Prod.fst || f.isAppOf ``Prod.snd) && isProjOf x a | _ => false

private def peelOrShareLet (goal : MVarId) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) (allowShare : Bool := true) : MetaM (Option MVarId) :=
  goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity spec.pred spec.arity do return some goal
  let args := target.getAppArgs
  let dom := args[spec.domIdx]!
  let encIn := args[spec.encInIdx]!
  let prog ← Core.betaReduce (← etaExpand args[spec.progIdx]!)
  let (closed, newProg?) ← lambdaTelescope prog fun xs b => do
    unless xs.size == 1 do return (false, none)
    let x := xs[0]!
    let mut cur := headBetaMData b
    let mut peeled := cur != b.consumeMData
    while true do
      cur := headBetaMData cur
      let .letE _ t v body _ := cur | break
      let eligible ← if !allowShare then pure false else
        if !v.hasFVar || v == x || isProjOf x.fvarId! v ||
            !v.containsFVar x.fvarId! || t.containsFVar x.fvarId! || t.hasExprMVar then
          pure false
        else if (← whnf (← inferType t)) != Expr.sort (Level.succ Level.zero) then pure false
        else withLocalDeclD `y t fun y =>
          pure (countFVarUpTo2 y.fvarId! (body.instantiate1 y) ≥ 2)
      if eligible then
        let vFn ← mkLambdaFVars xs v; let pairTy ← mkAppM ``Prod #[dom, t]
        let bFn ← withLocalDeclD `p pairTy fun p => do
          mkLambdaFVars #[p] ((body.instantiate1 (← mkAppM ``Prod.snd #[p])).replaceFVar x
            (← mkAppM ``Prod.fst #[p]))
        if ← tryM do
            let encMid ← mkFreshExprMVar (← mkAppM ``Function.Embedding #[t, listBoolTy])
            let hv ← mkFreshExprMVar
              (← mkAppOptM ``ComputableInPolyTime #[dom, t, vFn, encIn, encMid])
            recSolve hv.mvarId!
            let encMid ← instantiateMVars encMid
            if encMid.hasExprMVar then throwError "undetermined let encoding"
            let newArgs := (args.set! spec.domIdx pairTy)
              |>.set! spec.encInIdx (← mkAppM ``encProd #[encIn, encMid]) |>.set! spec.progIdx bFn
            let hb ← mkFreshExprMVar (mkAppN target.getAppFn newArgs)
            recSolve hb.mvarId!
            let hpair ← mkAppM ``ComputableInPolyTime.prod
              #[← mkAppOptM ``ComputableInPolyTime.id' #[dom, encIn], ← instantiateMVars hv]
            let prf ← mkAppM spec.compRule #[← instantiateMVars hb, hpair]
            unless ← withConfig (fun c => { c with zeta := true, zetaHave := true })
                (isDefEq (← inferType prf) target) do throwError "let step mismatch"
            goal.assign prf
        then return (true, none)
      cur := headBetaMData (body.instantiate1 v)
      peeled := true
    if peeled then return (false, some (← mkLambdaFVars xs cur))
    return (false, none)
  if closed then return none
  let some newProg := newProg? | return some goal
  let newTarget := mkAppN target.getAppFn (args.set! spec.progIdx newProg)
  let ok ← withNewMCtxDepth <|
    withConfig (fun c => { c with zeta := true, zetaHave := true }) (isDefEq target newTarget)
  if ok then return some (← goal.replaceTargetDefEq newTarget)
  return some goal

private def oracleNormSimpLemmas : Array Name := #[
  ``StateT.run_pure, ``StateT.run_bind, ``StateT.run_map, ``StateT.run_get, ``StateT.run_set,
  ``StateT.run_modify, ``StateT.run_modifyGet, ``StateT.run_lift, ``StateT.run_monadLift,
  ``monadLift_self, ``Internal.stateT_run_liftM, ``Internal.stateT_run_monadLift,
  ``StateT.run_seqRight, ``StateT.run_seqLeft, ``Internal.stateT_run_ite,
  ``Internal.stateT_run_dite, ``dite_eq_ite, ``Internal.stateT_run_cond, ``Bool.cond_eq_ite,
  ``Internal.stateT_run_optionElim, ``Internal.stateT_run_sumElim, ``bind_pure, ``pure_bind,
  ``bind_assoc, ``OracleCodec.toWord_pure, ``OracleCodec.toWord_bind, ``OracleCodec.toWord_map,
  ``OracleCodec.toWord_sample, ``OracleCodec.toWord_query, ``Internal.toWord_ite,
  ``Internal.toWord_optionElim, ``Internal.toWord_sumElim,
  ``OracleCodec.run_adapt, ``OracleCodec.interpret_adapt, ``Internal.runState_adapt
]

private def isRawStateTCombinatorApp (e : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr)) := do
  let e := e.consumeMData
  unless e.isApp && !e.isAppOf ``StateT.run do return none
  let fn := e.appFn!.consumeMData
  let fnHead := fn.getAppFn.constName?
  if fnHead == some ``ProbOracleComp.runState || fnHead == some ``OracleComp.interpret then
    return none
  let isStateTHead := fnHead.any fun n => #[
    ``Bind.bind, ``Pure.pure, ``Functor.map, ``SeqRight.seqRight, ``SeqLeft.seqLeft,
    ``get, ``set, ``modifyGet, ``MonadState.get, ``MonadState.set, ``MonadState.modifyGet,
    ``MonadStateOf.get, ``MonadStateOf.set, ``MonadStateOf.modifyGet, ``modify, ``StateT.lift,
    ``liftM, ``monadLift, ``MonadLift.monadLift, ``MonadLiftT.monadLift, ``ite, ``dite, ``cond,
    ``Option.elim, ``Sum.elim
  ].contains n
  unless isStateTHead do return none
  let fnTy := (← instantiateMVars (← inferType fn)).consumeMData
  if fnTy.isAppOfArity ``StateT 3 then
    let #[σ, m, α] := fnTy.getAppArgs | return none
    return some (σ, m, α, fn, e.appArg!)
  return none

private def wrapRawStateTApps (e : Expr) : MetaM Expr :=
  Lean.Meta.transform e (pre := fun s => do
    if let some (σ, m, α, fn, arg) ← isRawStateTCombinatorApp s then
      let wrapped ← mkAppOptM ``StateT.run #[σ, m, α, fn, arg]
      if ← withNewMCtxDepth (isDefEq s wrapped) then return .visit wrapped
    return .continue)

private def tryNormalizeOracleProgram (goal : MVarId) (spec : PredSpec) :
    MetaM (Option MVarId) := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity spec.pred spec.arity do return none
  let args := target.getAppArgs
  let dom := args[spec.domIdx]!
  let prog ← Core.betaReduce (← etaExpand args[spec.progIdx]!)
  let hasNormTarget := (prog.find? fun
    | .const n _ => #[
        ``StateT, ``StateT.run, ``StateT.lift, ``get, ``set, ``modifyGet, ``MonadState.get,
        ``MonadState.set, ``MonadState.modifyGet, ``MonadStateOf.get, ``MonadStateOf.set,
        ``MonadStateOf.modifyGet, ``modify, ``liftM, ``monadLift, ``MonadLift.monadLift,
        ``MonadLiftT.monadLift, ``OracleCodec.toWord, ``OracleCodec.adapt, ``dite, ``cond
      ].contains n
    | _ => false).isSome
  unless hasNormTarget do return none
  let ofEqRule := if spec.pred == ``IsOraclePPTOn then ``IsOraclePPTOn.of_eq
    else ``Internal.isPPTOn_of_eq
  let mut thms : SimpTheorems := {}
  for name in oracleNormSimpLemmas do thms ← thms.addConst name
  let cfg : Simp.Config := { zeta := false, zetaDelta := false, zetaHave := false, decide := false }
  let ctx ← Simp.mkContext (config := cfg) (simpTheorems := #[thms])
  let saved ← saveState
  try
    let (newProg, eqProof) ← withLocalDeclD `a dom fun a => do
      let body0 := (mkApp prog a).headBeta
      let (res, _) ← Lean.Meta.simp (← wrapRawStateTApps body0) ctx
      let body2 ← flattenStructMatches res.expr
      if body2 == body0 then throwError "no norm progress"
      return (← mkLambdaFVars #[a] body2, ← mkLambdaFVars #[a] (← mkEqSymm (← res.getProof)))
    let newGoal ← mkFreshExprMVar (mkAppN target.getAppFn (args.set! spec.progIdx newProg))
    let prf ← mkAppM ofEqRule #[newGoal, eqProof]
    unless ← isDefEq (← inferType prf) target do throwError "of_eq mismatch"
    goal.assign prf; return some newGoal.mvarId!
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    saved.restore; return none

private def runSideTactic (goal : MVarId) (act : TacticM Unit) : MetaM Bool := do
  let saved ← saveState
  try
    let rem ← (Lean.Elab.Tactic.run goal <| Term.withoutErrToSorry <| withoutRecover act).run'
    if rem.isEmpty then return true
    saved.restore; return false
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    saved.restore; return false

private def tryRealizePPT (goal : MVarId) : MetaM Bool := do
  if ← goal.withContext (hasMVarEncIn (← goal.getType)) then return false
  runSideTactic goal (evalTactic (← `(tactic| realize_ppt)))

private def dischargeSideObligation (goal : MVarId) : MetaM Bool := do
  if ← goal.isAssigned then return true
  Cslib.Tactic.withoutEncodingGuard do
    if ← goal.withContext do pure ((← instantiateMVars (← goal.getType)).isAppOf ``PolyBounded) then
      if ← runSideTactic goal (evalTactic (← `(tactic| first | assumption | growth_poly))) then
        return true
    if ← tryM do
        let (_, g) ← goal.intros
        g.withContext do
          for decl in ← getLCtx do
            if decl.isImplementationDetail || decl.isLet then continue
            if ← tryM do
                for sg in ← g.apply decl.toExpr do
                  if ← sg.isAssigned then continue
                  unless ← runSideTactic sg
                      (evalTactic (← `(tactic| first | assumption | rfl | omega))) do
                    throwError "hyp subgoal failed"
              then return
          throwError "no hyp applied"
      then return true
    if ← runSideTactic goal (do
        evalTactic (← `(tactic| intros))
        evalTactic (← `(tactic|
          first | assumption | exact Nat.le_add_right _ _ | (enc_len; omega) | omega))) then
      return true
    runSideTactic goal do
      evalTactic (← `(tactic| intros))
      for _ in [0:3] do
        let stepped ← withMainContext do
          for decl in ← getLCtx do
            if decl.isImplementationDetail then continue
            let ty ← instantiateMVars decl.type
            if ty.isAppOf ``Membership.mem && (ty.find? fun
                | .const n _ => n == ``OracleComp.support || n == ``PMF.support
                | _ => false).isSome then
              let id := mkIdent decl.userName
              try evalTactic (← `(tactic| supp_cases $id)); return true
              catch ex => if ex.isInterrupt then throw ex
              return false
          return false
        if !stepped then break
      evalTactic (← `(tactic|
        all_goals first | assumption | exact Nat.le_add_right _ _ | (enc_len; omega) | omega))

private def tryRuleOn (recSolve : MVarId → MetaM Unit) (spec : PredSpec)
    (g : MVarId) (r : Name) : MetaM Bool :=
  tryM do applyThmProgFirst g (← mkConstWithFreshMVarLevels r) spec recSolve

private def tryRulesOn (recSolve : MVarId → MetaM Unit) (spec : PredSpec)
    (g : MVarId) (rs : Array Name) : MetaM Bool :=
  rs.anyM (tryRuleOn recSolve spec g)

private def recordFailOn (hint : IO.Ref (Option String)) (t : Expr) : MetaM Unit := do
  if (← hint.get).isNone then hint.set (some (← ppExpr t).pretty)

private def isNullaryFiniteInductive (ty : Expr) : MetaM (Option Expr) := do
  let ty := (← whnfR ty).consumeMData
  let some indName := ty.getAppFn.constName? | return none
  if #[``Bool, ``Option, ``Sum, ``Unit, ``PUnit].contains indName then return none
  let some (.inductInfo ind) := (← getEnv).find? indName | return none
  if ind.ctors.length < 2 || ind.numIndices != 0 then return none
  for c in ind.ctors do
    let some (.ctorInfo ci) := (← getEnv).find? c | return none
    if ci.numFields != 0 then return none
  synthInstance? (← mkAppM ``Finite #[ty])

/-- Split a multi-branch `match` or `casesOn` on a finite nullary inductive via
`IsOraclePPTOn.finite_cases` or `IsPPTOn.finite_cases` and certify each constructor branch. -/
private def tryFiniteCases (goal : MVarId) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity spec.pred spec.arity do return false
  let args := target.getAppArgs
  let dom := args[spec.domIdx]!; let encIn := args[spec.encInIdx]!
  let prog ← Core.betaReduce (← etaExpand args[spec.progIdx]!)
  tryM do
    let some (opTy, finInst, tagFn, branchFn) ← lambdaTelescope prog fun xs b => do
        unless xs.size == 1 do return none
        let x := xs[0]!; let b := b.consumeMData
        if let some (.str indName "casesOn") := b.getAppFn.constName? then
          let some (.inductInfo ind) := (← getEnv).find? indName | return none
          let bArgs := b.getAppArgs
          if bArgs.size ≥ ind.numParams + 2 && bArgs[ind.numParams + 1]!.containsFVar x.fvarId! then
            let opTy ← inferType bArgs[ind.numParams + 1]!
            if let some finInst ← isNullaryFiniteInductive opTy then
              let branchFn ← withLocalDeclD `op opTy fun op =>
                mkLambdaFVars #[op, x] (mkAppN b.getAppFn (bArgs.set! (ind.numParams + 1) op))
              return some (opTy, finInst, ← mkLambdaFVars #[x] bArgs[ind.numParams + 1]!, branchFn)
        let some m ← matchMatcherApp? b | return none
        unless m.alts.size ≥ 2 && m.remaining.isEmpty do return none
        for idx in [:m.discrs.size] do
          let d := m.discrs[idx]!
          if !d.containsFVar x.fvarId! then continue
          let dTy ← whnfR (← inferType d)
          if let some finInst ← isNullaryFiniteInductive dTy then
            let branchFn ← withLocalDeclD `op dTy fun op =>
              mkLambdaFVars #[op, x] { m with discrs := m.discrs.set! idx op }.toExpr
            return some (dTy, finInst, ← mkLambdaFVars #[x] d, branchFn)
          if dTy.isAppOfArity ``Prod 2 then
            if let some finInst ← isNullaryFiniteInductive (dTy.getArg! 0) then
              let d2 ← mkAppM ``Prod.snd #[d]
              let branchFn ← withLocalDeclD `op (dTy.getArg! 0) fun op => do
                let pair ← mkAppM ``Prod.mk #[op, d2]
                mkLambdaFVars #[op, x] { m with discrs := m.discrs.set! idx pair }.toExpr
              return some (dTy.getArg! 0, finInst,
                ← mkLambdaFVars #[x] (← mkAppM ``Prod.fst #[d]), branchFn)
        return none
      | throwError "no finite inductive match"
    let tagEnc ← mkFreshExprMVar (← mkAppM ``Function.Embedding #[opTy, listBoolTy])
    let htag ← mkFreshExprMVar
      (← mkAppOptM ``ComputableInPolyTime #[dom, opTy, tagFn, encIn, tagEnc])
    recSolve htag.mvarId!
    let hbranch ← mkFreshExprMVar (← withLocalDeclD `op opTy fun op => do
      mkForallFVars #[op] (mkAppN target.getAppFn
        (args.set! spec.progIdx (← Core.betaReduce (mkApp branchFn op)))))
    let (opFv, gBody) ← hbranch.mvarId!.intro1
    for sub in ← gBody.cases opFv do
      let gCase ← sub.mvarId.withContext do
        let t ← instantiateMVars (← sub.mvarId.getType)
        replaceTargetIfDefEq sub.mvarId t (← flattenStructMatches (← normNoZeta t))
      recSolve gCase
    let mut tagEnc ← instantiateMVars tagEnc
    if tagEnc.hasExprMVar then
      let enc ← defaultOpEncoding opTy
      unless ← isDefEq tagEnc enc do throwError "finite_cases: undetermined tag encoding"
      tagEnc ← instantiateMVars tagEnc
    if tagEnc.hasExprMVar then throwError "finite_cases: undetermined tag encoding"
    let htag ← instantiateMVars htag; let hbranch ← instantiateMVars hbranch
    let prf ← instantiateMVars <| ← if spec.pred == ``IsOraclePPTOn then
      mkAppOptM ``IsOraclePPTOn.finite_cases
        #[none, none, none, none, none, none, opTy, finInst, tagEnc, tagFn, branchFn, none,
          htag, hbranch]
    else
      mkAppOptM ``IsPPTOn.finite_cases
        #[none, none, opTy, finInst, none, none, tagEnc, tagFn, branchFn, htag, hbranch]
    if prf.hasExprMVar && !(← instantiateMVars target).hasExprMVar then
      throwError "finite_cases: unassigned metavariable"
    unless ← isDefEq (← inferType prf) target do throwError "finite_cases mismatch"
    goal.assign prf

private def matchLocalOracleCert? (dom outTy innerProg : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr)) := do
  let innerProg ← Core.betaReduce (← etaExpand innerProg)
  let (head, headName?) ← lambdaTelescope innerProg fun _ b =>
    do pure (b.getAppFn, ← effectiveHead? b)
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dty ← flattenStructMatches (← whnfR (← unfoldOracleWrappers
      (← instantiateMVars decl.type).consumeMData)).consumeMData
    unless dty.isAppOfArity ``IsOraclePPTOn 7 do continue
    let certDom := dty.getAppArgs[1]!; let certOut := dty.getAppArgs[2]!
    let certEncIn := dty.getAppArgs[4]!
    let certProg ← Core.betaReduce (← etaExpand dty.getAppArgs[6]!)
    let (certHead, certHeadName?) ← lambdaTelescope certProg fun _ b =>
      do pure (b.getAppFn, ← effectiveHead? b)
    if certHead == head || (headName?.isSome && certHeadName? == headName?) then
      let saved ← saveState
      try
        let arg ← mkTupleArgMVar dom certDom
        let composed ← withLocalDeclD `x dom fun x =>
          mkLambdaFVars #[x] (mkApp certProg (mkApp arg x))
        unless ← withReducible (isDefEq (← withReducible (reduce composed)) innerProg) do
          throwError "mismatch"
        unless ← isDefEq certOut outTy do throwError "out mismatch"
        return some (certDom, certEncIn, certProg, ← instantiateMVars arg, decl.toExpr)
      catch ex =>
        if ex.isInterrupt || ex.isRuntime then throw ex
        saved.restore
  return none

private def resolveInnerOracle (innerOp dom outTy encIn encOut innerFn : Expr)
    (recSolve : MVarId → MetaM Unit) : MetaM (Expr × Expr) := do
  if let some (certDom, source, _, prepFn, hcert) ← matchLocalOracleCert? dom outTy innerFn then
    return (hcert, ← solveMVar recSolve (← mkAppOptM ``ComputableInPolyTime
      #[dom, certDom, prepFn, encIn, source]))
  let hprog ← solveMVar recSolve (← mkAppOptM ``IsOraclePPTOn
    #[innerOp, dom, outTy, none, encIn, encOut, innerFn])
  return (hprog, ← mkAppOptM ``ComputableInPolyTime.id' #[dom, encIn])

private def mkHandlerPair (dom innerOp handlerFn : Expr) : MetaM (Expr × Expr) := do
  let callTy ← mkAppM ``Prod #[dom, ← mkAppM ``Prod #[innerOp, listBoolTy]]
  let pair ← withLocalDeclD `p callTy fun p => do
    mkLambdaFVars #[p] (mkApp2 handlerFn (← mkAppM ``Prod.fst #[p])
      (← mkAppM ``Prod.snd #[p])).headBeta
  return (callTy, pair)

/-- Deterministically lower stateless open `OracleComp.interpret` by resolving the inner oracle
program against local certificates and instantiating `operationEncoding` concretely. -/
private def tryOpenStatelessInterpret (goal : MVarId) (recSolve : MVarId → MetaM Unit) :
    MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``IsOraclePPTOn 7 do return false
  let #[extOp, dom, outTy, decExt, encIn, encOut, prog0] := target.getAppArgs | return false
  tryM do
    let some (innerOp, handlerFn, innerFn) ← lambdaTelescope
        (← Core.betaReduce (← etaExpand prog0)) fun xs b => do
        unless xs.size == 1 do return none
        let x := xs[0]!; let b := b.consumeMData
        unless b.isAppOf ``OracleComp.interpret && b.getAppNumArgs ≥ 7 do return none
        let iArgs := b.getAppArgs; let sumH := iArgs[5]!.consumeMData
        unless sumH.isAppOf ``OracleComp.sumHandler && sumH.getAppNumArgs ≥ 7 do return none
        let sArgs := sumH.getAppArgs; let qTy ← whnfR sArgs[1]!
        unless qTy.isAppOfArity ``Prod 2 do return none
        return some (qTy.getArg! 0, ← mkLambdaFVars #[x] sArgs[6]!, ← mkLambdaFVars #[x] iArgs[6]!)
      | throwError "not stateless interpret"
    let opEnc ← defaultOpEncoding innerOp
    let (hprog, hprep) ← resolveInnerOracle innerOp dom outTy encIn encOut innerFn recSolve
    let (callTy, handlerPair) ← mkHandlerPair dom innerOp handlerFn
    let hhandler ← solveMVar recSolve (← mkAppOptM ``IsOraclePPTOn #[extOp, callTy, listBoolTy,
      decExt, ← mkAppM ``encStatelessHandlerCall #[encIn, opEnc], mkConst ``encBits, handlerPair])
    let prf ← mkAppM ``IsOraclePPTOn.interpret_preprocess_open #[hprog, hprep, hhandler]
    unless ← isDefEq (← inferType prf) target do throwError "interpret mismatch"
    goal.assign prf

/-- Deterministically lower stateless closed `ProbOracleComp.run` against a `ProbComp` oracle. -/
private def tryClosedStatelessRun (goal : MVarId) (recSolve : MVarId → MetaM Unit) :
    MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``IsPPTOn 5 do return false
  let #[dom, outTy, encIn, encOut, prog0] := target.getAppArgs | return false
  tryM do
    let some (innerOp, oracleFn, innerFn) ← lambdaTelescope
        (← Core.betaReduce (← etaExpand prog0)) fun xs b => do
        unless xs.size == 1 do return none
        let x := xs[0]!; let b := b.consumeMData
        unless b.isAppOf ``ProbOracleComp.run && b.getAppNumArgs ≥ 5 do return none
        let rArgs := b.getAppArgs; let qTy ← whnfR rArgs[0]!
        unless qTy.isAppOfArity ``Prod 2 do return none
        return some (qTy.getArg! 0, ← mkLambdaFVars #[x] rArgs[4]!, ← mkLambdaFVars #[x] rArgs[3]!)
      | throwError "not stateless run"
    let opEnc ← defaultOpEncoding innerOp
    let (hprog, hprep) ← resolveInnerOracle innerOp dom outTy encIn encOut innerFn recSolve
    let partialPrf ← mkAppOptM ``IsOraclePPTOn.isPPTOn_run
      #[innerOp, none, outTy, dom, none, none, encIn, encOut, opEnc, none, oracleFn, none,
        hprog, hprep]
    let .forallE _ horacleTy _ _ := ← whnf (← inferType partialPrf)
      | throwError "expected horacle"
    let prf := mkApp partialPrf (← solveMVar recSolve horacleTy)
    unless ← isDefEq (← inferType prf) target do throwError "run mismatch"
    goal.assign prf

/-- Deterministically lower `OracleCodec.functionOracle` (stateful or stateless, closed `IsPPTOn`
or open `IsOraclePPTOn`) by extracting the codec and typed handler directly. -/
private def tryFunctionOracle (goal : MVarId) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity spec.pred spec.arity do return false
  let args := target.getAppArgs; let dom := args[spec.domIdx]!
  let domW ← whnfR dom
  let encIn := (← whnfR (← instantiateMVars args[spec.encInIdx]!)).consumeMData
  unless domW.isAppOfArity ``Prod 2 && encIn.isAppOfArity ``encProd 4 do return false
  let callerTy := domW.getArg! 0
  let callerEnc := encIn.getArg! 2; let restEnc := (← whnfR (encIn.getArg! 3)).consumeMData
  tryM do
    let some (isState, opTy, qTy, rTy, cExpr, typedLam) ← lambdaTelescope
        (← Core.betaReduce (← etaExpand args[spec.progIdx]!)) fun xs b => do
        unless xs.size == 1 do return none
        let x := xs[0]!; let b := b.consumeMData
        let (isState, foApp) :=
          if b.isAppOfArity ``StateT.run 5 &&
              b.getAppArgs[3]!.consumeMData.isAppOf ``OracleCodec.functionOracle then
            (true, b.getAppArgs[3]!.consumeMData)
          else if b.isAppOf ``OracleCodec.functionOracle then (b.getAppNumArgs ≥ 9, b)
          else (false, b)
        unless foApp.isAppOf ``OracleCodec.functionOracle && foApp.getAppNumArgs ≥ 8 do return none
        let fArgs := foApp.getAppArgs
        let rTy ← lambdaTelescope fArgs[2]! fun _ r => pure r
        let xFst ← mkAppM ``Prod.fst #[x]
        let typedLam ← withLocalDeclD `caller callerTy fun caller => do
          let body ← Lean.Meta.transform fArgs[6]! (pre := fun s =>
            return if s == xFst then .done caller else .continue)
          if body.containsFVar x.fvarId! then throwError "typed handler uses request/state"
          mkLambdaFVars #[caller] body
        return some (isState, fArgs[0]!, fArgs[1]!, rTy, fArgs[3]!, typedLam)
      | throwError "not functionOracle"
    unless restEnc.isAppOfArity ``encProd 4 do throwError "expected prod enc"
    let (opEnc, stateInfo?) ←
      if isState then
        let reqEnc := (← whnfR (restEnc.getArg! 2)).consumeMData
        let restDom ← whnfR (domW.getArg! 1)
        unless reqEnc.isAppOfArity ``encProd 4 && restDom.isAppOfArity ``Prod 2 do
          throwError "expected req enc"
        pure (reqEnc.getArg! 2, some (restDom.getArg! 1, restEnc.getArg! 3))
      else pure (restEnc.getArg! 2, none)
    let qEnc ← mkFreshExprMVar (← mkAppM ``Function.Embedding #[qTy, listBoolTy])
    let rEnc ← mkFreshExprMVar (← mkAppM ``Function.Embedding #[rTy, listBoolTy])
    let decFn ← mkAppOptM ``OracleCodec.decodeQuery #[opTy, qTy, none, cExpr]
    let hdec ← solveMVar recSolve (← mkAppOptM ``ComputableInPolyTime
      #[← mkAppM ``Prod #[opTy, listBoolTy], ← mkAppM ``Option #[qTy], decFn,
        ← mkAppM ``encProd #[opEnc, mkConst ``encBits], ← mkAppM ``encSilentOption #[qEnc]])
    let qEnc ← instantiateMVars qEnc
    let qrTy ← mkAppM ``Prod #[qTy, rTy]
    let encRepFn ← withLocalDeclD `p qrTy fun p => do
      let emb ← mkAppOptM ``OracleCodec.encodeReply
        #[opTy, qTy, none, cExpr, ← mkAppM ``Prod.fst #[p]]
      mkLambdaFVars #[p] (← mkAppM ``DFunLike.coe #[emb, ← mkAppM ``Prod.snd #[p]])
    let hencRep ← solveMVar recSolve (← mkAppOptM ``ComputableInPolyTime
      #[qrTy, listBoolTy, encRepFn, ← mkAppM ``encProd #[qEnc, rEnc], mkConst ``encBits])
    let rEnc ← instantiateMVars rEnc
    let partialPrf ← match (spec.pred == ``IsOraclePPTOn, stateInfo?) with
      | (false, none) =>
        mkAppOptM ``IsPPTOn.functionOracle_stateless
          #[opTy, qTy, rTy, callerTy, callerEnc, opEnc, qEnc, rEnc, cExpr, hdec, hencRep, typedLam]
      | (false, some (stTy, stEnc)) =>
        mkAppOptM ``IsPPTOn.functionOracle_state
          #[opTy, qTy, rTy, callerTy, stTy, callerEnc, opEnc, qEnc, rEnc, stEnc, cExpr, hdec,
            hencRep, typedLam]
      | (true, none) =>
        mkAppOptM ``IsOraclePPTOn.functionOracle_stateless
          #[opTy, args[0]!, qTy, rTy, callerTy, callerEnc, opEnc, qEnc, rEnc, cExpr, hdec,
            hencRep, args[3]!, typedLam]
      | (true, some (stTy, stEnc)) =>
        mkAppOptM ``IsOraclePPTOn.functionOracle_open
          #[opTy, args[0]!, qTy, rTy, callerTy, stTy, callerEnc, opEnc, qEnc, rEnc, stEnc, cExpr,
            hdec, hencRep, args[3]!, typedLam]
    let .forallE _ htTy _ _ := ← whnf (← inferType partialPrf) | throwError "expected ht"
    let prf ← instantiateMVars (mkApp partialPrf (← solveMVar recSolve htTy))
    if (← instantiateMVars qEnc).hasExprMVar || (← instantiateMVars rEnc).hasExprMVar ||
        (prf.hasExprMVar && !(← instantiateMVars target).hasExprMVar) then
      throwError "functionOracle: unassigned metavariable"
    unless ← isDefEq (← inferType prf) target do throwError "functionOracle mismatch"
    goal.assign prf

/-- Deterministically lower guarded-query `ProbOracleComp.simulate` without higher-order pair
inversion on `valid (a, req)` / `encode (a, req)`. -/
private def trySimulateGuarded (goal : MVarId) (recSolve : MVarId → MetaM Unit) :
    MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``IsOraclePPTOn 7 do return false
  let #[extOp, dom, outTy, decExt, encIn, encOut, prog0] := target.getAppArgs | return false
  tryM do
    let some (innerOp, validFn, encodeFn, innerFn) ← lambdaTelescope
        (← Core.betaReduce (← etaExpand prog0)) fun xs b => do
        unless xs.size == 1 do return none
        let x := xs[0]!; let b := b.consumeMData
        unless b.isAppOf ``ProbOracleComp.simulate && b.getAppNumArgs ≥ 7 do return none
        let sArgs := b.getAppArgs; let qTy ← whnfR sArgs[0]!
        unless qTy.isAppOfArity ``Prod 2 do return none
        let innerOp := qTy.getArg! 0
        let callTy ← mkAppM ``Prod #[dom, ← mkAppM ``Prod #[innerOp, listBoolTy]]
        lambdaTelescope (← Core.betaReduce (← etaExpand sArgs[5]!)) fun rs hb => do
          unless rs.size == 1 do return none
          let r := rs[0]!; let hb := hb.consumeMData
          unless hb.isAppOfArity ``ite 5 do return none
          let #[_, condProp, _, yesBr, _] := hb.getAppArgs | return none
          let condBool := match condProp.consumeMData.eq? with
            | some (_, lhs, rhs) => if rhs.isConstOf ``Bool.true then lhs else condProp
            | none => condProp
          let yesBr := yesBr.consumeMData
          unless yesBr.isAppOf ``ProbOracleComp.query && yesBr.getAppNumArgs ≥ 3 do return none
          let mkPairFn (e : Expr) : MetaM Expr := withLocalDeclD `p callTy fun p => do
            let p1 ← mkAppM ``Prod.fst #[p]; let p2 ← mkAppM ``Prod.snd #[p]
            mkLambdaFVars #[p] ((e.replaceFVar x p1).replaceFVar r p2)
          return some (innerOp, ← mkPairFn condBool, ← mkPairFn yesBr.getAppArgs[2]!,
            ← mkLambdaFVars #[x] sArgs[6]!)
      | throwError "not guarded simulate"
    let opEnc ← defaultOpEncoding innerOp; let extEnc ← defaultOpEncoding extOp
    let callTy ← mkAppM ``Prod #[dom, ← mkAppM ``Prod #[innerOp, listBoolTy]]
    let callEnc ← mkAppM ``encProd #[encIn, ← mkAppM ``encProd #[opEnc, mkConst ``encBits]]
    let hprog ← solveMVar recSolve (← mkAppOptM ``IsOraclePPTOn
      #[innerOp, dom, outTy, none, encIn, encOut, innerFn])
    let hvalid ← solveMVar recSolve (← mkAppOptM ``ComputableInPolyTime
      #[callTy, mkConst ``Bool, validFn, callEnc, mkConst ``encBool])
    let henc ← solveMVar recSolve (← mkAppOptM ``ComputableInPolyTime
      #[callTy, ← mkAppM ``Prod #[extOp, listBoolTy], encodeFn, callEnc,
        ← mkAppM ``encProd #[extEnc, mkConst ``encBits]])
    let prf ← mkAppOptM ``IsOraclePPTOn.simulate_guardedQueriesTo
      #[innerOp, extOp, dom, outTy, none, decExt, none, encIn, encOut, opEnc, extEnc, innerFn,
        hprog, validFn, encodeFn, hvalid, henc]
    unless ← isDefEq (← inferType prf) target do throwError "guarded simulate mismatch"
    goal.assign prf

private def tryOracleSumElim (goal : MVarId) (recSolve : MVarId → MetaM Unit) : MetaM Bool :=
  goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``IsOraclePPTOn 7 do return false
  let #[op, dom, outTy, decOp, encIn, encOut, prog0] := target.getAppArgs | return false
  tryM do
    let some (tyL, tyR, sFn, onLeftFn, onRightFn) ← lambdaTelescope
        (← Core.betaReduce (← etaExpand prog0)) fun xs b => do
        unless xs.size == 1 do return none
        let x := xs[0]!; let b := b.consumeMData
        unless b.isAppOfArity ``Sum.elim 6 do return none
        let #[tyL, tyR, _, fL, fR, discr] := b.getAppArgs | return none
        let mkBr (ty f : Expr) : MetaM Expr := do
          withLocalDeclD `p (← mkAppM ``Prod #[dom, ty]) fun p => do
            mkLambdaFVars #[p] (mkApp (f.replaceFVar x (← mkAppM ``Prod.fst #[p]))
              (← mkAppM ``Prod.snd #[p])).headBeta
        return some (tyL, tyR, ← mkLambdaFVars #[x] discr, ← mkBr tyL fL, ← mkBr tyR fR)
      | throwError "not sumElim"
    let encL ← mkFreshExprMVar (← mkAppM ``Function.Embedding #[tyL, listBoolTy])
    let encR ← mkFreshExprMVar (← mkAppM ``Function.Embedding #[tyR, listBoolTy])
    let hs ← solveMVar recSolve (← mkAppOptM ``ComputableInPolyTime
      #[dom, ← mkAppM ``Sum #[tyL, tyR], sFn, encIn, ← mkAppM ``encSum #[encL, encR]])
    let hL ← solveMVar recSolve (← mkAppOptM ``IsOraclePPTOn #[op, ← mkAppM ``Prod #[dom, tyL],
      outTy, decOp, ← mkAppM ``encProd #[encIn, ← instantiateMVars encL], encOut, onLeftFn])
    let hR ← solveMVar recSolve (← mkAppOptM ``IsOraclePPTOn #[op, ← mkAppM ``Prod #[dom, tyR],
      outTy, decOp, ← mkAppM ``encProd #[encIn, ← instantiateMVars encR], encOut, onRightFn])
    let prf ← instantiateMVars (← mkAppM ``IsOraclePPTOn.sumElim #[hs, hL, hR])
    if (← instantiateMVars encL).hasExprMVar || (← instantiateMVars encR).hasExprMVar ||
        (prf.hasExprMVar && !(← instantiateMVars target).hasExprMVar) then
      throwError "sumElim: unassigned metavariable"
    unless ← isDefEq (← inferType prf) target do throwError "sumElim mismatch"
    goal.assign prf

/-- Resolve `enc_structure` constructors and projections directly even when their namespace is not
open. -/
private def tryEncStructureRule (goal : MVarId) (target body encOut : Expr)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := do
  let env ← getEnv
  if (body.consumeMData.getAppFn.constName?.map env.isConstructor).getD false then
    if let some encName := encOut.consumeMData.getAppFn.constName? then
      let mkRule := encName.appendAfter "_mk_polyTime"
      if env.contains mkRule then
        if ← tryRuleOn recSolve polyTimeSpec goal mkRule then return true
  let fieldName? : Option Name := match body.consumeMData with
    | .proj structName idx _ =>
      let fields := getStructureFields env structName
      if h : idx < fields.size then some fields[idx] else none
    | e => match e.getAppFn.constName? with
      | some c => if (env.getProjectionFnInfo? c).isSome then
          match c with | .str _ f => some (Name.mkSimple f) | _ => none
        else none
      | none => none
  if let some fieldName := fieldName? then
    let suffix := s!"_{fieldName}_polyTime"
    let collect (e : Expr) (acc : Array Name) : Array Name :=
      e.foldConsts acc fun n acc =>
        if env.contains (n.appendAfter suffix) && !acc.contains n then acc.push n else acc
    let mut encNames := collect target.getAppArgs[3]! #[]
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        encNames := collect (← instantiateMVars decl.type) encNames
    for encName in encNames do
      if ← tryRuleOn recSolve polyTimeSpec goal (encName.appendAfter suffix) then return true
  return false

private def codecPolyTimeRule? (proj : Name) (c : Expr) : Option Name :=
  let suf := if proj == ``OracleCodec.encodeQuery then "encodeQuery"
    else if proj == ``OracleCodec.decodeQuery then "decodeQuery" else "encodeReply"
  let tag? :=
    if c.isAppOf ``OracleCodec.id then some "id"
    else if c.isAppOf ``OracleCodec.bitStrings || c.isAppOf ``OracleCodec.bitString then
      some "bitStrings"
    else if c.isAppOf ``OracleCodec.withOp then some "withOp"
    else if c.isAppOf ``OracleCodec.sum && suf != "encodeReply" then some "sum"
    else if c.isAppOf ``OracleCodec.comap then some "comap"
    else none
  tag?.map fun t => `Cslib.OracleCodec ++ Name.mkSimple s!"computableInPolyTime_{t}_{suf}"

private def tryCodecPolyTime (goal : MVarId) (body : Expr)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := do
  let tryComp (mkH : MetaM Expr) : MetaM Bool :=
    tryM do applyCertWithArg goal (← mkH) polyTimeSpec recSolve
  if body.isAppOf ``PartialDecoder.decode && body.getAppNumArgs ≥ 3 then
    if ← tryRuleOn recSolve polyTimeSpec goal ``Internal.partialDecoder_comp then return true
    if ← tryComp (mkAppM ``PartialDecoder.computable #[body.getAppArgs[2]!]) then return true
  if body.isAppOf ``Decoder.decode && body.getAppNumArgs ≥ 3 then
    if ← tryComp (mkAppM ``Decoder.computableInPolyTime #[body.getAppArgs[2]!]) then return true
  for (fn, r) in #[
      (``Cslib.Crypto.byteBitsBE, ``Cslib.Crypto.computableInPolyTime_byteBitsBE),
      (``Cslib.Crypto.bytesToBitsBE, ``Cslib.Crypto.computableInPolyTime_bytesToBitsBE),
      (``Cslib.Crypto.FixedBytes.toList, ``Cslib.Crypto.computableInPolyTime_fixedBytes_toList)] do
    if body.isAppOf fn then
      if ← tryApplyOrPreprocess goal (mkConstWithFreshMVarLevels r) polyTimeSpec recSolve then
        return true
  let proj? : Option (Name × Expr) :=
    if (body.isAppOf ``OracleCodec.encodeQuery || body.isAppOf ``OracleCodec.decodeQuery) &&
        body.getAppNumArgs ≥ 4 then
      some (body.getAppFn.constName!, body.getAppArgs[3]!.consumeMData)
    else if body.isAppOfArity ``DFunLike.coe 6 then
      let f := body.getAppArgs[4]!.consumeMData
      if f.isAppOf ``OracleCodec.encodeReply && f.getAppNumArgs ≥ 4 then
        some (``OracleCodec.encodeReply, f.getAppArgs[3]!.consumeMData)
      else none
    else none
  if let some (proj, cExpr) := proj? then
    if let some r := codecPolyTimeRule? proj cExpr then
      if ← tryApplyOrPreprocess goal (mkConstWithFreshMVarLevels r) polyTimeSpec recSolve then
        return true
  return false

private def polyTimeDispatch : Array (Name × Array Name) := #[
  (``Prod.mk, #[``ComputableInPolyTime.prod]),
  (``DFunLike.coe, #[``ComputableInPolyTime.encoding_comp]),
  (``HAdd.hAdd, #[``ComputableInPolyTime.unary_add', ``ComputableInPolyTime.binary_add']),
  (``HSub.hSub, #[``ComputableInPolyTime.unary_sub', ``ComputableInPolyTime.binary_sub']),
  (``HMul.hMul, #[``ComputableInPolyTime.unary_mul', ``ComputableInPolyTime.binary_mul']),
  (``HDiv.hDiv, #[``ComputableInPolyTime.binary_div']),
  (``HMod.hMod, #[``ComputableInPolyTime.binary_mod']),
  (``BEq.beq, #[``ComputableInPolyTime.beq]), (``Bool.not, #[``ComputableInPolyTime.bool_not]),
  (``Bool.and, #[``ComputableInPolyTime.bool_and']),
  (``Bool.or, #[``ComputableInPolyTime.bool_or']),
  (``List.cons, #[``ComputableInPolyTime.cons', ``ComputableInPolyTime.bitsCons]),
  (``HAppend.hAppend, #[``ComputableInPolyTime.bitsAppend, ``ComputableInPolyTime.listAppend]),
  (``ite, #[``ComputableInPolyTime.ite, ``ComputableInPolyTime.ite_decide]),
  (``Option.elim, #[``ComputableInPolyTime.optionElimWithInput]),
  (``Option.map, #[``ComputableInPolyTime.optionMapWithInput]),
  (``Option.getD, #[``ComputableInPolyTime.optionGetDWithInput]),
  (``Sum.elim, #[``ComputableInPolyTime.sumElimWithInput]),
  (``List.map, #[``ComputableInPolyTime.mapToBitsWithInput, ``ComputableInPolyTime.mapWithInput]),
  (``List.flatMap, #[``ComputableInPolyTime.flatMapToBitsWithInput,
    ``ComputableInPolyTime.flatMapWithInput])]

private def provePolyTimeGoal (goal : MVarId) (hint : IO.Ref (Option String))
    (recSolve : MVarId → MetaM Unit) : MetaM Unit := do
  let some goal ← peelOrShareLet goal polyTimeSpec recSolve | return
  let target := (← Core.betaReduce (← instantiateMVars (← goal.getType))).consumeMData
  let prog ← Core.betaReduce (← etaExpand target.getAppArgs[2]!)
  let encOut := (← whnfR (← instantiateMVars target.getAppArgs[4]!)).consumeMData
  let body ← lambdaTelescope prog fun _ b => pure b.consumeMData
  if ← tryLocalCall goal polyTimeSpec recSolve then return
  if ← tryOraclePPTRules goal polyTimeSpec recSolve then return
  if ← tryCodecPolyTime goal body recSolve then return
  if ← tryEncStructureRule goal target body encOut recSolve then return
  let tbl := oraclePptExt.getState (← getEnv)
  let hasSpecial := (prog.find? fun
    | .const n _ => #[``PartialDecoder.decode, ``OracleCodec.encodeQuery,
        ``OracleCodec.decodeQuery, ``OracleCodec.encodeReply, ``Cslib.Crypto.byteBitsBE,
        ``Cslib.Crypto.bytesToBitsBE, ``Cslib.Crypto.FixedBytes.toList].contains n ||
      tbl.byHead.contains (``ComputableInPolyTime, n)
    | _ => false).isSome
  if body.isAppOf ``Option.some then
    if ← tryApplyOrPreprocess goal (mkConstWithFreshMVarLevels ``ComputableInPolyTime.optionSome)
        polyTimeSpec recSolve then return
  if !hasSpecial then
    if ← tryRealizePPT goal then return
  for (h, rs) in polyTimeDispatch do
    if body.isAppOf h then if ← tryRulesOn recSolve polyTimeSpec goal rs then return
  if ← tryFunPropHead goal polyTimeSpec recSolve then return
  if ← tryRealizePPT goal then return
  recordFailOn hint target
  throwError "realize_oracle_ppt: cannot certify{indentExpr target}"

private def provePPTGoal (goal : MVarId) (hint : IO.Ref (Option String))
    (recSolve : MVarId → MetaM Unit) : MetaM Unit := do
  let some goal ← peelOrShareLet goal pptSpec recSolve | return
  let target := (← Core.betaReduce (← instantiateMVars (← goal.getType))).consumeMData
  if ← tryLocalCall goal pptSpec recSolve then return
  if ← tryOraclePPTRules goal pptSpec recSolve then return
  if let some g' ← tryNormalizeOracleProgram goal pptSpec then
    recSolve g'; return
  let body ← lambdaTelescope (← Core.betaReduce (← etaExpand target.getAppArgs[4]!))
    fun _ b => pure b.consumeMData
  let tryRules := tryRulesOn recSolve pptSpec goal
  if body.isAppOf ``OracleCodec.functionOracle ||
      (body.isAppOfArity ``StateT.run 5 &&
        body.getAppArgs[3]!.consumeMData.isAppOf ``OracleCodec.functionOracle) then
    if ← tryFunctionOracle goal pptSpec recSolve then return
    if ← tryRules #[``IsPPTOn.functionOracle_state, ``IsPPTOn.functionOracle_stateless] then return
  if body.isAppOf ``ProbOracleComp.run then
    if ← tryClosedStatelessRun goal recSolve then return
    if ← tryRules #[``IsOraclePPTOn.isPPTOn_runEmptyOracle, ``IsOraclePPTOn.isPPTOn_run] then return
  if body.isAppOfArity ``StateT.run 5 &&
      (body.getAppArgs[3]!.consumeMData.isAppOf ``ProbOracleComp.runState ||
        body.getAppArgs[3]!.consumeMData.isAppOf ``OracleComp.interpret) then
    if ← tryRules #[``isPPTOn_runState_cachedSamplerOracle,
        ``IsOraclePPTOn.run_interpret_preprocess_of_finite,
        ``IsOraclePPTOn.run_interpret_preprocess_of_cons_le,
        ``IsOraclePPTOn.run_interpret_preprocess_of_state_le,
        ``IsOraclePPTOn.run_interpret_preprocess_of_bounded_growth,
        ``IsOraclePPTOn.isPPTOn_runState] then return
  for (h, rs) in #[
      (``cachedSamplerOracle, #[``isPPTOn_cachedSamplerOracle]),
      (``Cslib.memoize, #[``IsPPTOn.memoize]), (``Pure.pure, #[``ComputableInPolyTime.isPPTOn]),
      (``ite, #[``IsPPTOn.cond, ``IsPPTOn.ite]), (``Option.elim, #[``IsPPTOn.optionElim]),
      (``Sum.elim, #[``Cslib.Tactic.RealizePPT.Internal.pptSumElim]),
      (``OracleComp.replicate, #[``IsPPTOn.replicate_bool, ``IsPPTOn.replicate]),
      (``List.mapM, #[``IsPPTOn.mapMWith]), (``Bind.bind, #[``IsPPTOn.bind_with]),
      (``Functor.map, #[``IsPPTOn.map_with])] do
    if body.isAppOf h then if ← tryRules rs then return
  if ← tryFiniteCases goal pptSpec recSolve then return
  if ← tryFunPropHead goal pptSpec recSolve then return
  if ← tryRealizePPT goal then return
  recordFailOn hint target; throwError "realize_oracle_ppt: cannot certify{indentExpr target}"

private def proveOraclePPTGoal (goal : MVarId) (hint : IO.Ref (Option String))
    (recSolve : MVarId → MetaM Unit) : MetaM Unit := do
  let some goal ← peelOrShareLet goal oraclePPTSpec recSolve true | return
  let target := (← Core.betaReduce (← instantiateMVars (← goal.getType))).consumeMData
  if ← tryLocalCall goal oraclePPTSpec recSolve then return
  if ← tryOraclePPTRules goal oraclePPTSpec recSolve then return
  if let some g' ← tryNormalizeOracleProgram goal oraclePPTSpec then recSolve g'; return
  let body ← lambdaTelescope (← Core.betaReduce (← etaExpand target.getAppArgs[6]!))
    fun _ b => pure b.consumeMData
  let tryRules := tryRulesOn recSolve oraclePPTSpec goal
  if body.isAppOfArity ``Functor.map 6 &&
      body.getAppArgs[5]!.consumeMData.isAppOf ``ProbOracleComp.query &&
      body.getAppArgs[4]!.consumeMData.isAppOf ``List.take then
    if ← tryRules #[``IsOraclePPTOn.query_take, ``IsOraclePPTOn.query_take_with] then return
  if body.isAppOf ``OracleCodec.functionOracle || (body.isAppOfArity ``StateT.run 5 &&
      body.getAppArgs[3]!.consumeMData.isAppOf ``OracleCodec.functionOracle) then
    if ← tryFunctionOracle goal oraclePPTSpec recSolve then return
    if ← tryRules #[``IsOraclePPTOn.functionOracle_open,
        ``IsOraclePPTOn.functionOracle_stateless] then return
  if body.isAppOf ``ProbOracleComp.simulate then
    if ← trySimulateGuarded goal recSolve then return
    if ← tryRules #[``renameQuery_ppt, ``IsOraclePPTOn.simulate_guardedQueriesTo,
        ``IsOraclePPTOn.simulate_guardedQueries, ``IsOraclePPTOn.isOraclePPTOn_simulate] then return
  if body.isAppOfArity ``StateT.run 5 &&
      body.getAppArgs[3]!.consumeMData.isAppOf ``OracleComp.interpret then
    if ← tryRules #[``IsOraclePPTOn.run_interpret_preprocess_open_of_finite,
        ``IsOraclePPTOn.run_interpret_preprocess_open_of_cons_le,
        ``IsOraclePPTOn.run_interpret_preprocess_open_of_state_le,
        ``IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth,
        ``IsOraclePPTOn.run_interpret_preprocess_open] then return
  if body.isAppOf ``OracleComp.interpret then
    if ← tryOpenStatelessInterpret goal recSolve then return
    if ← tryRules #[``IsOraclePPTOn.interpret_preprocess_open] then return
  if body.isAppOf ``OracleComp.replicate then
    let encOut := (← whnfR (← instantiateMVars target.getAppArgs[5]!)).consumeMData
    let rules := if encOut.isConstOf ``encBits then
      #[``IsOraclePPTOn.replicate_bool, ``IsOraclePPTOn.replicate]
      else #[``IsOraclePPTOn.replicate, ``IsOraclePPTOn.replicate_bool]
    if ← tryRules rules then return
  if body.isAppOf ``Sum.elim then if ← tryOracleSumElim goal recSolve then return
  for (h, rs) in #[
      (``OracleCodec.queryWord, #[``IsOraclePPTOn.queryWord]),
      (``FunctionOracleComp.singleOracle, #[``IsOraclePPTOn.singleOracle]),
      (``Cslib.memoize, #[``IsOraclePPTOn.memoize]),
      (``List.mapM, #[``IsOraclePPTOn.mapM_query_take, ``IsOraclePPTOn.mapMWith]),
      (``List.foldlM, #[``IsOraclePPTOn.foldlMWith_of_finite,
        ``IsOraclePPTOn.foldlMWith_of_bounded_growth]),
      (``Fin.foldlM, #[``IsOraclePPTOn.finFoldlM_of_finite,
        ``IsOraclePPTOn.finFoldlM_of_bounded_growth]),
      (``OracleComp.iterate, #[``IsOraclePPTOn.iterateWith_of_finite,
        ``IsOraclePPTOn.iterateWith_of_bounded_growth, ``IsOraclePPTOn.iterate_of_bounded_growth]),
      (``Pure.pure, #[``ComputableInPolyTime.isOraclePPTOn]),
      (``ProbOracleComp.sample, #[``IsPPTOn.isOraclePPTOn]),
      (``ite, #[``IsOraclePPTOn.cond, ``IsOraclePPTOn.ite]),
      (``Option.elim, #[``IsOraclePPTOn.optionElim]),
      (``Bind.bind, #[``IsOraclePPTOn.bind_with]),
      (``Functor.map, #[``IsOraclePPTOn.map_with])] do
    if body.isAppOf h then if ← tryRules rs then return
  if ← tryFiniteCases goal oraclePPTSpec recSolve then return
  if ← tryFunPropHead goal oraclePPTSpec recSolve then return
  if ← tryRealizePPT goal then return
  recordFailOn hint target; throwError "realize_oracle_ppt: cannot certify{indentExpr target}"

private partial def proveGoal (depth : Nat) (hint : IO.Ref (Option String))
    (goal : MVarId) : MetaM Unit :=
  goal.withContext do
    if depth == 0 then throwError "realize_oracle_ppt: recursion depth exceeded"
    let target := (← Core.betaReduce (← instantiateMVars (← goal.getType))).consumeMData
    let goal ← replaceTargetIfDefEq goal target
      (← flattenStructMatches (← unfoldOracleWrappers target))
    goal.withContext do
      let target0 := (← Core.betaReduce (← instantiateMVars (← goal.getType))).consumeMData
      let target := (← whnfR target0).consumeMData
      let goal ← replaceTargetIfDefEq goal target0 target
      let recSolve (sg : MVarId) : MetaM Unit := proveGoal (depth - 1) hint sg
      if target.isAppOfArity ``IsOraclePPTOn 7 then proveOraclePPTGoal goal hint recSolve; return
      if target.isAppOfArity ``IsPPTOn 5 then provePPTGoal goal hint recSolve; return
      if target.isAppOfArity ``ComputableInPolyTime 5 then
        provePolyTimeGoal goal hint recSolve; return
      if ← dischargeSideObligation goal then return
      recordFailOn hint target
      throwError "realize_oracle_ppt: unsupported goal{indentExpr target}"

/-- Syntax-directed oracle-PPT certificate lowering tactic.
Automates `IsOraclePPT`, `IsOraclePPTOn`, `IsPPT`, `IsPPTOn`, and `ComputableInPolyTime` goals
across `StateT` handlers, stateful and stateless oracle substitution, bounded loops
(`OracleComp.replicate`, `List.mapM`, `List.foldlM`, `Fin.foldlM`, `OracleComp.iterate`),
framed `enc_structure`/`dec_structure` records, `OracleCodec` and byte/bitstring codecs,
and custom `@[oracle_ppt]` lemmas, delegating pure and closed PPT subgoals to `realize_ppt`. -/
syntax (name := realizeOraclePptTactic) "realize_oracle_ppt" (" [" ident,* "]")? : tactic

/-- Elaborator for `realize_oracle_ppt`. -/
@[tactic realizeOraclePptTactic]
def evalRealizeOraclePPT : Tactic := fun stx => do
  let hints := match stx with
    | `(tactic| realize_oracle_ppt [$hints,*]) => hints.getElems | _ => #[]
  mapGoalAndCertHyps unfoldOracleWrappers
  Cslib.Tactic.prepareCertificateGoal hints (zetaReduceGoal := false)
  mapGoalAndCertHyps unfoldOracleWrappers; mapGoalAndCertHyps normNoZeta
  for _ in [0:3] do
    let before ← (← getMainGoal).getType
    mapGoalAndCertHyps flattenStructMatches
    try Cslib.Tactic.runOptionMatchToElim (zeta := false)
    catch ex => if ex.isInterrupt then throw ex
    try evalTactic (← `(tactic| sum_match_to_elim)) catch ex => if ex.isInterrupt then throw ex
    mapGoalAndCertHyps normNoZeta; mapGoalAndCertHyps flattenStructMatches
    if (← (← getMainGoal).getType) == before then break
  Cslib.Tactic.PolyTime.Internal.withPlainRuleCache <| Cslib.Tactic.withEncodingGuard do
    liftMetaTactic fun goal => do
      let hint ← IO.mkRef (none : Option String)
      try
        proveGoal 64 hint goal
        if (← instantiateMVars (mkMVar goal)).hasExprMVar then
          throwError "realize_oracle_ppt: proof contains unassigned metavariables"
        return []
      catch ex =>
        if let some msg ← hint.get then
          throwError "{ex.toMessageData}\nfirst failing subgoal:\n{msg}"
        throw ex

end Cslib.Tactic.RealizeOraclePPT

end
