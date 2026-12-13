/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
public import CslibFrontier.Computability.Probabilistic.AffineHash

import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Classes.PH.Oracle
import CslibFrontier.Computability.Complexity.Classes.ValiantVazirani
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Cai's `NP^O` oracle language and bit-by-bit prefix witness extraction

This submodule defines the parameterized `NP^O` oracle language `caiOracle V_raw` used in Cai's
theorem (`S₂P ⊆ ZPP^NP`, [Cai][Cai2007]) together with its bit-by-bit prefix self-reduction
`extractBitsProgram`.

## Main definitions

* `Cslib.Complexity.CaiOracleQuery`, `Cslib.Complexity.encCaiOracleQuery`: structured query
  parameterizing both YES-survivability/hashed-isolation queries (`isZ = false`) and NO-killer
  queries (`isZ = true`).
* `Cslib.Complexity.caiQueryHolds`, `Cslib.Complexity.caiOracle`: the oracle predicate and its
  encoded bitstring language.
* `Cslib.Complexity.extractBitsProgram`: `WordQueryComp` program extracting a full witness bit by
  bit via prefix queries to `caiOracle`.

## Main results

* `Cslib.Complexity.caiOracle_mem_NPWithOracle`: `caiOracle` lies in `NP^O` whenever `V_raw` is
  computable in `P^O`.
* `Cslib.Complexity.isOraclePPTOn_extractBitsProgram`,
  `Cslib.Complexity.interpret_extractBitsProgram`: polynomial-time oracle realizability and
  correctness of prefix witness extraction.

## References

* [J.-Y. Cai, *S₂^p ⊆ ZPP^{NP}*][Cai2007]
-/

public section

namespace Cslib.Complexity

open Probability Turing.MultiTapeTM BitString LinearHash

/-- Query submitted by Cai's algorithm to the `NP` oracle:
- when `isZ = false`, checks `∃ y : List Bool` of length `lenY` extending `prefixBits`, satisfying
  `hashZero hashDim lenY hashSeed y = true`, and satisfying `V_raw (instWord, y ++ z) = true` for
  all `z ∈ sideList`;
- when `isZ = true`, checks `∃ z : List Bool` of length `lenZ` extending `prefixBits`, satisfying
  `V_raw (instWord, y ++ z) = false` for all `y ∈ sideList`. -/
structure CaiOracleQuery where
  /-- Whether the query searches for a `z`-witness (`true`) or a `y`-witness (`false`). -/
  isZ : Bool
  /-- Encoded input instance bitstring. -/
  instWord : List Bool
  /-- Length `m` of the `y`-witness. -/
  lenY : ℕ
  /-- Length `mZ` of the `z`-witness. -/
  lenZ : ℕ
  /-- Output bit-width of the affine hash filter (when `isZ = false`). -/
  hashDim : ℕ
  /-- Seed bitstring of the affine hash filter. -/
  hashSeed : List Bool
  /-- Counterexample list (`sideZ` when `isZ = false`, `sideY` when `isZ = true`). -/
  sideList : List (List Bool)
  /-- Fixed prefix required of the witness during bit-by-bit extraction. -/
  prefixBits : List Bool
  deriving DecidableEq

/-- Bitstring encoding for `CaiOracleQuery`. -/
enc_structure encCaiOracleQuery : CaiOracleQuery where
  isZ : encBool, instWord : encBits, lenY : encUnary, lenZ : encUnary,
  hashDim : encUnary, hashSeed : encBits, sideList : (encList encBits), prefixBits : encBits

/-- Total decoder helper from flat tuples to `CaiOracleQuery`. -/
private def caiQueryFromTuple :
    Bool × List Bool × ℕ × ℕ × ℕ × List Bool × List (List Bool) × List Bool → CaiOracleQuery
  | (isZ, instWord, lenY, lenZ, hashDim, hashSeed, sideList, prefixBits) =>
    ⟨isZ, instWord, lenY, lenZ, hashDim, hashSeed, sideList, prefixBits⟩

private def caiQueryToTuple (q : CaiOracleQuery) :
    Bool × List Bool × ℕ × ℕ × ℕ × List Bool × List (List Bool) × List Bool :=
  (q.isZ, q.instWord, q.lenY, q.lenZ, q.hashDim, q.hashSeed, q.sideList, q.prefixBits)

private def caiQueryDecoder : Decoder encCaiOracleQuery :=
  Decoder.map
    (Decoder.pair Decoder.bool (Decoder.pair Decoder.bits (Decoder.pair Decoder.unary
      (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary
        (Decoder.pair Decoder.bits (Decoder.pair (Decoder.list Decoder.bits) Decoder.bits)))))))
    caiQueryFromTuple caiQueryToTuple (fun _ => rfl) fun t => by
      rcases t with ⟨isZ, instWord, lenY, lenZ, hashDim, hashSeed, sideList, prefixBits⟩
      rw [encCaiOracleQuery_apply]
      rfl

/-- Parameter bundle passed to `List.map` when encoding signed verifier queries for
`caiOracle_mem_NPWithOracle`. -/
private structure CaiSideCtx where
  isZ : Bool
  instWord : List Bool
  cand : List Bool

private enc_structure encCaiSideCtx : CaiSideCtx where
  isZ : encBool, instWord : encBits, cand : encBits

/-- Proposition decided by the `NP^O` oracle language `caiOracle V_raw`. -/
@[expose] def caiQueryHolds (V_raw : List Bool × List Bool → Bool) (q : CaiOracleQuery) : Prop :=
  if q.isZ then
    ∃ z : List Bool, z.length = q.lenZ ∧ q.prefixBits <+: z ∧
      ∀ y ∈ q.sideList, V_raw (q.instWord, y ++ z) = false
  else
    ∃ y : List Bool, y.length = q.lenY ∧ q.prefixBits <+: y ∧
      hashZero q.hashDim q.lenY q.hashSeed y = true ∧
      ∀ z ∈ q.sideList, V_raw (q.instWord, y ++ z) = true

/-- Encoded `NP^O` oracle language queried by Cai's algorithm for raw verifier `V_raw`. -/
@[expose] def caiOracle (V_raw : List Bool × List Bool → Bool) : Set (List Bool) :=
  encCaiOracleQuery '' {q : CaiOracleQuery | caiQueryHolds V_raw q}

private def caiBadWord (ctx : CaiSideCtx) (u : List Bool) : List Bool :=
  [ctx.isZ] ++
    encProd encBits encBits (ctx.instWord, if ctx.isZ then u ++ ctx.cand else ctx.cand ++ u)

private def caiOracleLocalOk (x : List Bool × List Bool) : Bool :=
  let q := caiQueryDecoder.decode x.1
  let cand := x.2.take (if q.isZ then q.lenZ else q.lenY)
  (encCaiOracleQuery q == x.1) && decide (q.prefixBits.length ≤ cand.length) &&
    (cand.take q.prefixBits.length == q.prefixBits) &&
    (q.isZ || hashZero q.hashDim q.lenY q.hashSeed cand)

private def caiOracleBadWords (x : List Bool × List Bool) : List (List Bool) :=
  let q := caiQueryDecoder.decode x.1
  q.sideList.map
    (caiBadWord ⟨q.isZ, q.instWord, x.2.take (if q.isZ then q.lenZ else q.lenY)⟩)

open Classical in
private noncomputable def caiOracleRawVer (signedG : Set (List Bool))
    (x : List Bool × List Bool) : Bool :=
  caiOracleLocalOk x && !((caiOracleBadWords x).any fun w => decide (w ∈ signedG))

private theorem computableInPolyTimeWithOracle_caiOracleRawVer (signedG : Set (List Bool)) :
    ComputableInPolyTimeWithOracle signedG (caiOracleRawVer signedG)
      (encProd encBits encBits) encBool := by
  have _ := caiQueryDecoder.computableInPolyTime
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool × List Bool =>
      hashZero p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encUnary (encProd encBits encBits))) encBool :=
    computableInPolyTime_hashZero (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt)
  have _ : ComputableInPolyTime (fun q : CaiOracleQuery => encCaiOracleQuery q)
      encCaiOracleQuery encBits :=
    ComputableInPolyTime.id'.encoding_comp
  have hlocal : ComputableInPolyTime caiOracleLocalOk (encProd encBits encBits) encBool := by
    realize_ppt [caiOracleLocalOk]
  have hbadList : ComputableInPolyTime caiOracleBadWords
      (encProd encBits encBits) (encList encBits) := by
    realize_ppt [caiOracleBadWords, caiBadWord]
  have hany := (computableInPolyTimeWithOracle_any_mem signedG).preprocess hbadList
  have hmapped := hany.map_with (g := fun x b => caiOracleLocalOk x && !b) (by realize_ppt)
  have hfn_eq : (fun a => caiOracleLocalOk a && !((caiOracleBadWords a).any fun word =>
      @decide (word ∈ signedG) (Classical.propDecidable _))) = caiOracleRawVer signedG := by
    funext x
    dsimp only [caiOracleRawVer]
  exact hfn_eq ▸ hmapped

private theorem targetLen_le_length_encCaiOracleQuery (q : CaiOracleQuery) :
    (if q.isZ then q.lenZ else q.lenY) ≤ (encCaiOracleQuery q).length := by
  cases q.isZ
  · simpa only [Bool.false_eq_true, ↓reduceIte, encUnary_apply, List.length_replicate] using
      encCaiOracleQuery_lenY_length_le q
  · simpa only [↓reduceIte, encUnary_apply, List.length_replicate] using
      encCaiOracleQuery_lenZ_length_le q

open Classical in
/-- Evaluating `queryBit (encCaiOracleQuery q)` against `languageOracle (caiOracle V_raw)`
decides `caiQueryHolds V_raw q`. -/
theorem interpret_queryBit_encCaiOracleQuery {V_raw : List Bool × List Bool → Bool}
    (q : CaiOracleQuery) :
    OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (queryBit (encCaiOracleQuery q)) =
      decide (q ∈ {q' : CaiOracleQuery | caiQueryHolds V_raw q'}) := by
  rw [interpret_queryBit, caiOracle, encCaiOracleQuery.injective.mem_set_image]

private theorem caiOracle_verifier_spec_mp {g : List Bool → Bool} {signedG : Set (List Bool)}
    (hcons_signedG : ∀ (b : Bool) (u : List Bool), ([b] ++ u) ∈ signedG ↔ g u = b)
    {w : List Bool} (hw : w ∈ caiOracle (fun p => g (encProd encBits encBits p))) :
    ∃ cert : List Bool, cert.length = w.length ∧ caiOracleRawVer signedG (w, cert) = true := by
  classical
  obtain ⟨q, hqHolds, rfl⟩ := hw
  have hlenY_le : q.lenY ≤ (encCaiOracleQuery q).length := by
    simpa only [encUnary_apply, List.length_replicate] using encCaiOracleQuery_lenY_length_le q
  have hlenZ_le : q.lenZ ≤ (encCaiOracleQuery q).length := by
    simpa only [encUnary_apply, List.length_replicate] using encCaiOracleQuery_lenZ_length_le q
  have hpad : ∀ {n : ℕ} {v : List Bool}, n ≤ (encCaiOracleQuery q).length →
      v.length = n → q.prefixBits <+: v →
      ∃ pad : List Bool, pad.length = (encCaiOracleQuery q).length ∧ pad.take n = v ∧
        q.prefixBits.length ≤ v.length ∧ v.take q.prefixBits.length = q.prefixBits := by
    intro n v hle hvLen hvPref
    refine ⟨v ++ List.replicate ((encCaiOracleQuery q).length - n) false, ?_,
      by simp only [← hvLen, List.take_left], hvPref.length_le, ?_⟩
    · simp only [List.length_append, List.length_replicate, hvLen]
      exact Nat.add_sub_of_le hle
    · obtain ⟨t, rfl⟩ := hvPref
      simp only [List.take_left]
  by_cases hzf : q.isZ = false
  · simp only [Set.mem_ofPred_eq, caiQueryHolds, hzf, Bool.false_eq_true, ↓reduceIte] at hqHolds
    obtain ⟨y, hyLen, hyPref, hyHash, hyAll⟩ := hqHolds
    obtain ⟨pad, hpadLen, htake, hpLen, hpTake⟩ := hpad hlenY_le hyLen hyPref
    refine ⟨pad, hpadLen, ?_⟩
    dsimp only [caiOracleRawVer, caiOracleLocalOk, caiOracleBadWords]
    simp only [caiQueryDecoder.decode_enc, hzf, Bool.false_eq_true, ↓reduceIte, htake,
      Bool.and_eq_true, beq_self_eq_true, decide_eq_true_eq, hpLen, hpTake, true_and,
      Bool.false_or, hyHash, Bool.not_eq_true', List.any_eq_false, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro u hu
    simp only [caiBadWord, Bool.false_eq_true, ↓reduceIte, hcons_signedG]
    rw [hyAll u hu]
    exact Bool.false_ne_true.symm
  · have hzt : q.isZ = true := Bool.eq_true_of_not_eq_false hzf
    simp only [Set.mem_ofPred_eq, caiQueryHolds, hzt, ↓reduceIte] at hqHolds
    obtain ⟨z, hzLen, hzPref, hzAll⟩ := hqHolds
    obtain ⟨pad, hpadLen, htake, hpLen, hpTake⟩ := hpad hlenZ_le hzLen hzPref
    refine ⟨pad, hpadLen, ?_⟩
    dsimp only [caiOracleRawVer, caiOracleLocalOk, caiOracleBadWords]
    simp only [caiQueryDecoder.decode_enc, hzt, ↓reduceIte, htake, Bool.and_eq_true,
      beq_self_eq_true, decide_eq_true_eq, hpLen, hpTake, true_and, Bool.true_or,
      Bool.not_eq_true', List.any_eq_false, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    intro u hu
    simp only [caiBadWord, ↓reduceIte, hcons_signedG]
    rw [hzAll u hu]
    exact Bool.false_ne_true

private theorem caiOracle_verifier_spec_mpr {g : List Bool → Bool} {signedG : Set (List Bool)}
    (hcons_signedG : ∀ (b : Bool) (u : List Bool), ([b] ++ u) ∈ signedG ↔ g u = b)
    {w : List Bool}
    (hver : ∃ cert : List Bool, cert.length = w.length ∧ caiOracleRawVer signedG (w, cert) = true) :
    w ∈ caiOracle (fun p => g (encProd encBits encBits p)) := by
  classical
  obtain ⟨cert, hcertLen, hver⟩ := hver
  dsimp only [caiOracleRawVer, caiOracleLocalOk, caiOracleBadWords] at hver
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    List.any_eq_false, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at hver
  rcases hver with ⟨⟨⟨⟨hqEnc, hpLen⟩, hpTake⟩, hhz⟩, hnoBad⟩
  set q := caiQueryDecoder.decode w
  have hlenY_le : q.lenY ≤ w.length := by
    rw [← hqEnc]
    simpa only [encUnary_apply, List.length_replicate] using encCaiOracleQuery_lenY_length_le q
  have hlenZ_le : q.lenZ ≤ w.length := by
    rw [← hqEnc]
    simpa only [encUnary_apply, List.length_replicate] using encCaiOracleQuery_lenZ_length_le q
  refine ⟨q, ?_, hqEnc⟩
  by_cases hzf : q.isZ = false
  · simp only [Set.mem_ofPred_eq, caiQueryHolds, hzf, Bool.false_eq_true, ↓reduceIte,
      Bool.false_or] at hpTake hhz hnoBad ⊢
    refine ⟨cert.take q.lenY, by rw [List.length_take, hcertLen, Nat.min_eq_left hlenY_le],
      hpTake ▸ List.take_prefix _ _, hhz, fun u hu => ?_⟩
    have hnb := hnoBad u hu
    simp only [caiBadWord, Bool.false_eq_true, ↓reduceIte, hcons_signedG] at hnb
    exact Bool.eq_true_of_not_eq_false hnb
  · have hzt : q.isZ = true := Bool.eq_true_of_not_eq_false hzf
    simp only [Set.mem_ofPred_eq, caiQueryHolds, hzt, ↓reduceIte] at hpTake hnoBad ⊢
    refine ⟨cert.take q.lenZ, by rw [List.length_take, hcertLen, Nat.min_eq_left hlenZ_le],
      hpTake ▸ List.take_prefix _ _, fun u hu => ?_⟩
    have hnb := hnoBad u hu
    simp only [caiBadWord, ↓reduceIte, hcons_signedG] at hnb
    exact Bool.eq_false_iff.mpr hnb

private theorem caiOracle_verifier_spec {g : List Bool → Bool} {signedG : Set (List Bool)}
    (hcons_signedG : ∀ (b : Bool) (u : List Bool), ([b] ++ u) ∈ signedG ↔ g u = b)
    (w : List Bool) :
    w ∈ caiOracle (fun p => g (encProd encBits encBits p)) ↔
      ∃ cert : List Bool, cert.length = w.length ∧ caiOracleRawVer signedG (w, cert) = true :=
  ⟨caiOracle_verifier_spec_mp hcons_signedG, caiOracle_verifier_spec_mpr hcons_signedG⟩

/-- For any polynomial-time `O`-oracle verifier `g` on bitstring pairs, the encoded query language
`caiOracle (fun p => g (encProd encBits encBits p))` lies in `NP^O`. -/
theorem caiOracle_mem_NPWithOracle {O : Set (List Bool)} {g : List Bool → Bool}
    (hg : ComputableInPolyTimeWithOracle O g encBits encBool) :
    caiOracle (fun p => g (encProd encBits encBits p)) ∈ NPWithOracle O encBits := by
  let signedG : Set (List Bool) :=
    {w | (!w.isEmpty && (g w.tail == w.headD false)) = true}
  have hsignedG : signedG ∈ PWithOracle O encBits :=
    ⟨_, (hg.preprocess (ComputableInPolyTime.tail (encA := encBool) (encL := encBits))).map_with
      (g := fun w b => !w.isEmpty && (b == w.headD false)) (by realize_ppt),
      fun _ => Iff.rfl⟩
  have hcons_signedG : ∀ (b : Bool) (u : List Bool), ([b] ++ u) ∈ signedG ↔ g u = b := by
    intro b u
    simp only [signedG, Set.mem_ofPred_eq, List.singleton_append, List.isEmpty_cons,
      Bool.not_false, List.tail_cons, List.headD_cons, Bool.true_and, beq_iff_eq]
  have hNP_signed :
      caiOracle (fun p => g (encProd encBits encBits p)) ∈ NPWithOracle signedG encBits :=
    mem_NPWithOracle.2 ⟨Polynomial.X, caiOracleRawVer signedG,
      computableInPolyTimeWithOracle_caiOracleRawVer signedG,
      fun w => by
        simpa only [encBits_apply, Polynomial.eval_X] using caiOracle_verifier_spec hcons_signedG w⟩
  exact NPWithOracle_subset_of_mem_PWithOracle hsignedG encBits hNP_signed

/-! ### Prefix witness extraction via oracle self-reduction -/

private def extractStepProgram (q₀ : CaiOracleQuery) (pref : List Bool) :
    WordQueryComp Unit (List Bool) :=
  (fun b => pref ++ [b]) <$> queryBit (encCaiOracleQuery { q₀ with prefixBits := pref ++ [true] })

/-- Bit-by-bit prefix self-reduction extracting a satisfying `y`- or `z`-witness for `q₀`. -/
def extractBitsProgram (q₀ : CaiOracleQuery) : WordQueryComp Unit (List Bool) :=
  OracleComp.iterate (if q₀.isZ then q₀.lenZ else q₀.lenY) (extractStepProgram q₀) []

private theorem isOraclePPTOn_extractStepProgram :
    IsOraclePPTOn (encProd encCaiOracleQuery encBits) encBits
      (fun pair : CaiOracleQuery × List Bool =>
        OracleComp.interpret ProbOracleComp.query (extractStepProgram pair.1 pair.2)) := by
  have _ : IsOraclePPTOn encBits encBool
      (fun w => OracleComp.interpret ProbOracleComp.query (queryBit w)) :=
    isOraclePPTOn_queryBit .id'
  simp only [extractStepProgram, OracleComp.interpret_map]
  realize_ppt

/-- `extractBitsProgram` is polynomial-time oracle-realizable and always outputs a witness of
length `if q₀.isZ then q₀.lenZ else q₀.lenY`. -/
theorem isOraclePPTOn_extractBitsProgram :
    IsOraclePPTOn encCaiOracleQuery encBits
        (fun q₀ => OracleComp.interpret ProbOracleComp.query (extractBitsProgram q₀)) ∧
      ∀ q₀ w, w ∈ OracleComp.support
          (OracleComp.interpret ProbOracleComp.query (extractBitsProgram q₀)) →
        w.length = if q₀.isZ then q₀.lenZ else q₀.lenY := by
  have hcount : ComputableInPolyTime (fun q₀ : CaiOracleQuery =>
      if q₀.isZ then q₀.lenZ else q₀.lenY) encCaiOracleQuery encUnary := by fun_prop
  have hsize : PolyBounded (fun q₀ => (encCaiOracleQuery q₀).length)
      (fun q₀ => (encCaiOracleQuery q₀).length) := PolyBounded.self
  have hit := IsOraclePPTOn.iterateWith_spec (input := encCaiOracleQuery)
    (stateEncoding := encBits)
    (count := fun q₀ => if q₀.isZ then q₀.lenZ else q₀.lenY)
    (initial := fun _ => [])
    (step := fun q₀ pref =>
      OracleComp.interpret ProbOracleComp.query (extractStepProgram q₀ pref))
    hcount (ComputableInPolyTime.const []) isOraclePPTOn_extractStepProgram
    (fun _ i pref => pref.length = i) (fun _ => rfl)
    (fun q₀ i pref _ hinv next hnext => by
      supp_cases hnext [extractStepProgram, OracleComp.interpret_map]
      simp only [List.length_append, List.length_singleton, hinv])
    hsize
    (fun q₀ i pref hi hinv => by
      simpa only [encBits_apply, hinv] using
        hi.trans (targetLen_le_length_encCaiOracleQuery q₀))
  refine ⟨?_, ?_⟩
  · simpa only [extractBitsProgram, OracleComp.interpret_iterate] using hit.1
  · intro q₀ w hw
    rw [extractBitsProgram, OracleComp.interpret_iterate] at hw
    exact hit.2 q₀ w hw

private theorem prefix_append_bool_of_lt {pref w : List Bool}
    (hpw : pref <+: w) (hlt : pref.length < w.length) :
    pref ++ [true] <+: w ∨ pref ++ [false] <+: w := by
  obtain ⟨t, ht⟩ := hpw
  have htne : t ≠ [] := by
    intro hnil
    rw [hnil, List.append_nil] at ht
    exact (Nat.ne_of_lt hlt) (congrArg List.length ht)
  rcases List.exists_cons_of_ne_nil htne with ⟨hd, tl, hdtl⟩
  have happ : pref ++ [hd] <+: w := ⟨tl, by
    rw [← ht, hdtl]
    simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
  cases hd
  · exact Or.inr happ
  · exact Or.inl happ

private theorem interpret_extractStepProgram {V_raw : List Bool × List Bool → Bool}
    {q₀ : CaiOracleQuery} {pref : List Bool}
    (hmem : { q₀ with prefixBits := pref } ∈ encCaiOracleQuery ⁻¹' caiOracle V_raw)
    (hlt : pref.length < (if q₀.isZ then q₀.lenZ else q₀.lenY)) :
    let pref' := OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (extractStepProgram q₀ pref)
    pref'.length = pref.length + 1 ∧
      { q₀ with prefixBits := pref' } ∈ encCaiOracleQuery ⁻¹' caiOracle V_raw := by
  classical
  simp only [Set.mem_preimage, caiOracle, encCaiOracleQuery.injective.mem_set_image,
    Set.mem_ofPred_eq, caiQueryHolds] at hmem
  dsimp only [extractStepProgram]
  rw [OracleComp.interpret_map]
  simp only [Functor.map, interpret_queryBit_encCaiOracleQuery]
  constructor
  · simp only [List.length_append, List.length_singleton]
  · simp only [Set.mem_preimage, caiOracle, encCaiOracleQuery.injective.mem_set_image]
    by_cases htrue : { q₀ with prefixBits := pref ++ [true] } ∈
        {q : CaiOracleQuery | caiQueryHolds V_raw q}
    · rw [decide_eq_true htrue]
      exact htrue
    · rw [decide_eq_false htrue]
      simp only [Set.mem_ofPred_eq, caiQueryHolds]
      by_cases hzf : q₀.isZ = false
      · simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hmem hlt ⊢
        obtain ⟨y, hyLen, hyPref, hyHash, hyAll⟩ := hmem
        rcases prefix_append_bool_of_lt hyPref (hyLen.symm ▸ hlt) with hpt | hpf
        · refine absurd ?_ htrue
          simp only [Set.mem_ofPred_eq, caiQueryHolds, hzf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨y, hyLen, hpt, hyHash, hyAll⟩
        · exact ⟨y, hyLen, hpf, hyHash, hyAll⟩
      · have hzt : q₀.isZ = true := Bool.eq_true_of_not_eq_false hzf
        simp only [hzt, ↓reduceIte] at hmem hlt ⊢
        obtain ⟨z, hzLen, hzPref, hzAll⟩ := hmem
        rcases prefix_append_bool_of_lt hzPref (hzLen.symm ▸ hlt) with hpt | hpf
        · refine absurd ?_ htrue
          simp only [Set.mem_ofPred_eq, caiQueryHolds, hzt, ↓reduceIte]
          exact ⟨z, hzLen, hpt, hzAll⟩
        · exact ⟨z, hzLen, hpf, hzAll⟩

/-- Interpreting `extractBitsProgram q₀` with `languageOracle (caiOracle V_raw)` when the
empty-prefix query holds yields a full witness `w` of target length satisfying
`{ q₀ with prefixBits := w }`. -/
theorem interpret_extractBitsProgram {V_raw : List Bool × List Bool → Bool}
    {q₀ : CaiOracleQuery}
    (hq₀ : { q₀ with prefixBits := [] } ∈ encCaiOracleQuery ⁻¹' caiOracle V_raw) :
    let w := OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (extractBitsProgram q₀)
    w.length = (if q₀.isZ then q₀.lenZ else q₀.lenY) ∧
      { q₀ with prefixBits := w } ∈ encCaiOracleQuery ⁻¹' caiOracle V_raw := by
  let targetLen := if q₀.isZ then q₀.lenZ else q₀.lenY
  have hind : ∀ i ≤ targetLen,
      let pref := OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (OracleComp.iterate i (extractStepProgram q₀) [])
      pref.length = i ∧ { q₀ with prefixBits := pref } ∈ encCaiOracleQuery ⁻¹' caiOracle V_raw := by
    intro i hi
    induction i with
    | zero => exact ⟨rfl, hq₀⟩
    | succ i ih =>
      obtain ⟨hlen, hmem⟩ := ih (Nat.le_of_succ_le hi)
      rw [OracleComp.interpret_id_iterate, Function.iterate_succ_apply',
        ← OracleComp.interpret_id_iterate]
      have hlt : (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
          (OracleComp.iterate i (extractStepProgram q₀) [])).length < targetLen := by
        rw [hlen]
        exact Nat.lt_of_succ_le hi
      have hres := interpret_extractStepProgram hmem hlt
      simpa only [hlen] using hres
  have hfin := hind targetLen le_rfl
  simpa only [extractBitsProgram] using hfin

end Cslib.Complexity
