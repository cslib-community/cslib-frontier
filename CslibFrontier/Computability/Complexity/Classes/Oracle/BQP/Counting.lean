/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Classical
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.PathSum
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Collapse
public import CslibFrontier.Computability.Complexity.Classes.PP.Oracle.Space
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Counting and space upper bounds for `BQPWithOracle`, and the `PSPACE` collapse

Extending the Feynman path-sum proof of `BQP ⊆ PP ⊆ PSPACE`
([Adleman, DeMarrais and Huang][AdlemanDeMarraisHuang1997],
[Bernstein and Vazirani][BernsteinVazirani1997], [Fortnow and Rogers][FortnowRogers1999]) via
`CslibFrontier/Computability/Complexity/Classes/Oracle/BQP/PathSum.lean` gives
`BQP^A ⊆ PP^A` (`Cslib.Complexity.BQPWithOracle_subset_PPWithOracle`) and hence `BQP^A ⊆ PSPACE`
whenever `A ∈ PSPACE` (`Cslib.Complexity.BQPWithOracle_subset_PSPACE`).

Iterating the single-instruction path simulator with
`Cslib.Probability.IsOraclePPTOn.iterateWith_of_bounded_growth` certifies `oraclePathRun` in
`FP^A`, placing `2 * oracleAcceptGap - 2^h` in `GapPWithOracle A` and deciding acceptance by
positivity (`Cslib.Complexity.mem_PPWithOracle_iff_exists_GapPWithOracle`). Combining with
`PP^A ⊆ PSPACE` for `A ∈ PSPACE` collapses `P^A = BPP^A = BQP^A = NP^A = PSPACE` for every
`PSPACE`-complete oracle `A`, and in particular for `TQBF`
([Baker, Gill and Solovay][BakerGillSolovay1975]; [Arora and Barak][AroraBarak09], Theorem 3.7).

**Source mapping and model.** Adleman, DeMarrais and Huang [AdlemanDeMarraisHuang1997] prove
`BQP ⊆ PP` for quantum Turing machines with algebraic amplitudes, and Fortnow and Rogers
[FortnowRogers1999] (Theorem 3.1, via Lemma 3.2) express acceptance probabilities of rational
quantum Turing machines as a `GapP` function over `5^{2t}`. As in
`CslibFrontier/Computability/Complexity/Classes/BQP/Counting.lean`, this module works with the
uniform fixed-gate oracle circuit families of `Cslib.Complexity.BQPWithOracle`, where Hadamard
branching gives denominator `2^h`.

## Main results

* `Cslib.Complexity.BQPWithOracle_subset_PPWithOracle`: `BQP^A ⊆ PP^A`.
* `Cslib.Complexity.BQPWithOracle_subset_PSPACE`: `BQP^A ⊆ PSPACE` when `A ∈ PSPACE`.
* `Cslib.Complexity.BQPWithOracle_eq_PSPACE`, `Cslib.Complexity.BPPWithOracle_eq_PSPACE`,
  `Cslib.Complexity.BQPWithOracle_eq_NPWithOracle`,
  `Cslib.Complexity.BPPWithOracle_eq_BQPWithOracle`,
  `Cslib.Complexity.PWithOracle_eq_BQPWithOracle`: collapse relative to any `PSPACE`-complete
  oracle.
* `Cslib.Complexity.BQPWithOracle_image_TQBF_eq_NPWithOracle`,
  `Cslib.Complexity.BPPWithOracle_image_TQBF_eq_BQPWithOracle`,
  `Cslib.Complexity.exists_BQPWithOracle_eq_NPWithOracle`,
  `Cslib.Complexity.exists_BPPWithOracle_eq_BQPWithOracle`: collapse relative to `TQBF`.

## References

* [L. Adleman, J. DeMarrais, M.-D. Huang, *Quantum computability*][AdlemanDeMarraisHuang1997]
* [E. Bernstein, U. Vazirani, *Quantum complexity theory*][BernsteinVazirani1997]
* [L. Fortnow, J. Rogers, *Complexity limitations on quantum computation*][FortnowRogers1999],
  Theorem 3.1, Lemma 3.2
* [T. Baker, J. Gill, R. Solovay, *Relativizations of the P =? NP Question*][BakerGillSolovay1975]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Theorem 3.7
-/

public section

namespace Cslib.Complexity

open Finset Probability Quantum _root_.Turing.MultiTapeTM

/-! ### `FP^A` certificate for `oraclePathRun` and `BQP^A ⊆ PP^A` -/

private abbrev PathLoopState := List (Option GateCode) × (List Bool × List Bool × Bool)

private abbrev encPathLoopState : PathLoopState ↪ List Bool :=
  encProd (encList (encOption encGateCode)) (encProd encBits (encProd encBits encBool))

private def pathLoopPopStep (a b : ℕ) (st : PathLoopState) : WordQueryComp Unit PathLoopState :=
  match st.1 with
  | [] => pure st
  | some g :: rest => pure (rest, pathStep st.2 g)
  | none :: rest =>
    if 0 < b ∧ a < st.2.1.length then
      match decodeQueryWord (st.2.1.take a) with
      | none => pure (rest, st.2)
      | some w =>
        (fun ans => (rest, st.2.1.set a (st.2.1.getD a false ^^ ans), st.2.2.1, st.2.2.2)) <$>
          queryBit w
    else pure (rest, st.2)

private theorem interpret_pathLoopPopStep (A : Set (List Bool)) (a b : ℕ) (st : PathLoopState) :
    OracleComp.interpret (m := Id) (languageOracle A) (pathLoopPopStep a b st) =
      match st.1 with
      | [] => st
      | inst :: rest => (rest, oraclePathStep A a b st.2 inst) := by
  rcases st with ⟨_ | ⟨_ | g, rest⟩, s, π, σ⟩
  · rfl
  · dsimp only [pathLoopPopStep, oraclePathStep]
    by_cases h : 0 < b ∧ a < s.length
    · rw [ite_eq_left h, ite_eq_left h]
      cases hdec : decodeQueryWord (s.take a) with
      | none =>
        rw [Option.elim_none, Bool.xor_false, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h.2, Option.getD_some, List.set_getElem_self]
        rfl
      | some w =>
        rw [OracleComp.interpret_map, Option.elim_some]
        change (rest, s.set a (s.getD a false ^^
          OracleComp.interpret (m := Id) (languageOracle A) (queryBit w)), π, σ) = _
        rw [interpret_queryBit]
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  · rfl

private theorem iterate_interpret_pathLoopPopStep (A : Set (List Bool)) (a b : ℕ)
    (gs : List (Option GateCode)) (inner : List Bool × List Bool × Bool) :
    OracleComp.interpret (m := Id) (languageOracle A)
      (OracleComp.iterate gs.length (pathLoopPopStep a b) (gs, inner)) =
      ([], gs.foldl (oraclePathStep A a b) inner) := by
  induction gs generalizing inner with
  | nil => rfl
  | cons inst rest ih =>
    rw [List.length_cons, OracleComp.iterate_succ_bind, OracleComp.interpret_bind]
    change OracleComp.interpret (m := Id) (languageOracle A)
      (OracleComp.iterate rest.length (pathLoopPopStep a b)
        (OracleComp.interpret (m := Id) (languageOracle A)
          (pathLoopPopStep a b (inst :: rest, inner)))) = _
    rw [interpret_pathLoopPopStep, List.foldl_cons]
    exact ih (oraclePathStep A a b inner inst)

private theorem length_encPathLoopState_step_le (a b : ℕ) (st next : PathLoopState)
    (hnext : next ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query (pathLoopPopStep a b st))) :
    (encPathLoopState next).length ≤ (encPathLoopState st).length + 0 := by
  rcases st with ⟨_ | ⟨_ | g, rest⟩, s, π, σ⟩
  · dsimp only [pathLoopPopStep] at hnext
    rw [OracleComp.interpret_pure] at hnext
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hnext
    omega
  · dsimp only [pathLoopPopStep] at hnext
    have htail : (encList (encOption encGateCode) rest).length <
        (encList (encOption encGateCode) (none :: rest)).length := by
      simp only [encList_cons, List.length_append, length_delimit]; omega
    split_ifs at hnext with h
    · cases hdec : decodeQueryWord (s.take a) with
      | none =>
        rw [hdec, OracleComp.interpret_pure] at hnext
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hnext
        simp only [length_encProd]; omega
      | some w =>
        rw [hdec, OracleComp.interpret_map] at hnext
        obtain ⟨ans, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
        simp only [length_encProd, encBits_apply, List.length_set]; omega
    · rw [OracleComp.interpret_pure] at hnext
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hnext
      simp only [length_encProd]; omega
  · dsimp only [pathLoopPopStep] at hnext
    rw [OracleComp.interpret_pure] at hnext
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hnext
    have htail : (encList (encOption encGateCode) rest).length <
        (encList (encOption encGateCode) (some g :: rest)).length := by
      simp only [encList_cons, List.length_append, length_delimit]; omega
    have hp : (encProd encBits (encProd encBits encBool) (pathStep (s, π, σ) g)).length ≤
        (encProd encBits (encProd encBits encBool) (s, π, σ)).length := by
      obtain ⟨_ | _, t, cs⟩ := g <;> simp [pathStep]
    simp only [length_encProd] at hp ⊢
    omega

private theorem pathLoopPopStep_interpret_eq (qW rW : ℕ) (st : PathLoopState) :
    OracleComp.interpret ProbOracleComp.query (pathLoopPopStep qW rW st) =
    if st.1.isEmpty then pure st
    else if (st.1.headD none).isSome then
      pure (st.1.tail, pathStep st.2 ((st.1.headD none).getD (false, 0, [])))
    else if decide (0 < rW ∧ qW < st.2.1.length) &&
        (decodeQueryWord (st.2.1.take qW)).isSome then
      (fun ans => (st.1.tail,
        if qW < st.2.1.length then
          st.2.1.take qW ++
            (st.2.1.getD qW false ^^ ans) :: st.2.1.drop (qW + 1)
        else st.2.1,
        st.2.2.1, st.2.2.2)) <$>
        OracleComp.interpret ProbOracleComp.query
          (queryBit ((decodeQueryWord (st.2.1.take qW)).getD []))
    else pure (st.1.tail, st.2) := by
  rcases st with ⟨_ | ⟨_ | g, rest⟩, s, π', σ⟩
  · rfl
  · simp only [pathLoopPopStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, Option.isSome_none, List.tail_cons]
    by_cases h : 0 < rW ∧ qW < s.length
    · rw [ite_eq_left h]
      simp only [decide_eq_true h, Bool.true_and]
      cases hdec : decodeQueryWord (s.take qW) with
      | none => simp
      | some w =>
        simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, OracleComp.interpret_map,
          List.set_eq_take_append_cons_drop]
    · rw [ite_eq_right h]
      simp [decide_eq_false h]
  · rfl

private theorem isOraclePPTOn_pathLoopPopStep {γ : Type} {encIn : γ ↪ List Bool}
    {qW rW : γ → ℕ}
    (hqW : ComputableInPolyTime qW encIn encUnary)
    (hrW : ComputableInPolyTime rW encIn encUnary) :
    IsOraclePPTOn (encProd encIn encPathLoopState) encPathLoopState
      (fun p : γ × PathLoopState =>
        OracleComp.interpret ProbOracleComp.query (pathLoopPopStep (qW p.1) (rW p.1) p.2)) := by
  let encP := encProd encIn encPathLoopState
  have hhd : ComputableInPolyTime (fun p : γ × PathLoopState => p.2.1.headD none)
      encP (encOption encGateCode) :=
    (ComputableInPolyTime.headD (encA := encOption encGateCode) none).comp (by polytime)
  have hgetG : ComputableInPolyTime
      (fun p : γ × PathLoopState => (p.2.1.headD none).getD (false, 0, []))
      encP encGateCode := by polytime
  have hpstep : ComputableInPolyTime
      (fun p : γ × PathLoopState => pathStep p.2.2 ((p.2.1.headD none).getD (false, 0, [])))
      encP (encProd encBits (encProd encBits encBool)) :=
    computableInPolyTime_pathStep.comp ((by polytime : ComputableInPolyTime
      (fun p : γ × PathLoopState => p.2.2) encP _).prod hgetG)
  have htakeQ : ComputableInPolyTime (fun p : γ × PathLoopState => p.2.2.1.take (qW p.1))
      encP encBits :=
    ComputableInPolyTime.bitsTakeWithInput (by polytime) (by polytime)
  have hdecQ := computableInPolyTime_decodeQueryWord htakeQ
  have hreq : ComputableInPolyTime
      (fun p : γ × PathLoopState => (decodeQueryWord (p.2.2.1.take (qW p.1))).getD [])
      encP encBits := by polytime
  have hcond3 : ComputableInPolyTime
      (fun p : γ × PathLoopState =>
        decide (0 < rW p.1 ∧ qW p.1 < p.2.2.1.length) &&
          (decodeQueryWord (p.2.2.1.take (qW p.1))).isSome) encP encBool := by
    have hc1 : ComputableInPolyTime (fun p : γ × PathLoopState => decide (0 < rW p.1))
        encP encBool := ComputableInPolyTime.unary_lt' (.const 0) (by polytime)
    have hc2 : ComputableInPolyTime (fun p : γ × PathLoopState => decide (qW p.1 < p.2.2.1.length))
        encP encBool := ComputableInPolyTime.unary_lt' (by polytime) (by polytime)
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.decide_and hc1 hc2)
      (ComputableInPolyTime.optionIsSome hdecQ)
  have hupd : ComputableInPolyTime
      (fun pa : (γ × PathLoopState) × Bool =>
        (pa.1.2.1.tail,
          if qW pa.1.1 < pa.1.2.2.1.length then
            pa.1.2.2.1.take (qW pa.1.1) ++
              (pa.1.2.2.1.getD (qW pa.1.1) false ^^ pa.2) :: pa.1.2.2.1.drop (qW pa.1.1 + 1)
          else pa.1.2.2.1,
          pa.1.2.2.2.1, pa.1.2.2.2.2)) (encProd encP encBool) encPathLoopState := by
    have hin : ComputableInPolyTime
        (fun pa : (γ × PathLoopState) × Bool => decide (qW pa.1.1 < pa.1.2.2.1.length))
        (encProd encP encBool) encBool :=
      ComputableInPolyTime.unary_lt' (by polytime) (by polytime)
    have hnewS : ComputableInPolyTime
        (fun pa : (γ × PathLoopState) × Bool =>
          if qW pa.1.1 < pa.1.2.2.1.length then
            pa.1.2.2.1.take (qW pa.1.1) ++
              (pa.1.2.2.1.getD (qW pa.1.1) false ^^ pa.2) :: pa.1.2.2.1.drop (qW pa.1.1 + 1)
          else pa.1.2.2.1) (encProd encP encBool) encBits :=
      ComputableInPolyTime.ite_decide hin
        (ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.bitsTakeWithInput (by polytime) (by polytime))
          (ComputableInPolyTime.bitsCons
            (ComputableInPolyTime.bool_xor.comp
              ((ComputableInPolyTime.bitsGetDWithInput (by polytime) (by polytime) false).prod
                (by polytime)))
            (ComputableInPolyTime.bitsDropWithInput (by polytime) (by polytime))))
        (by polytime)
    polytime
  simp only [pathLoopPopStep_interpret_eq]
  refine IsOraclePPTOn.cond (by polytime) (by polytime : ComputableInPolyTime
    (fun p : γ × PathLoopState => p.2) encP encPathLoopState).isOraclePPTOn ?_
  refine IsOraclePPTOn.cond (ComputableInPolyTime.optionIsSome hhd)
    (by polytime : ComputableInPolyTime (fun p : γ × PathLoopState =>
      (p.2.1.tail, pathStep p.2.2 ((p.2.1.headD none).getD (false, 0, []))))
      encP encPathLoopState).isOraclePPTOn ?_
  refine IsOraclePPTOn.cond hcond3 ((isOraclePPTOn_queryBit hreq).map_with hupd)
    (by polytime : ComputableInPolyTime (fun p : γ × PathLoopState => (p.2.1.tail, p.2.2))
      encP encPathLoopState).isOraclePPTOn

private theorem computableInPolyTimeWithOracle_oraclePathRun {γ : Type} {encIn : γ ↪ List Bool}
    (A : Set (List Bool)) {qW rW : γ → ℕ} {gs : γ → List (Option GateCode)}
    {x π : γ → List Bool}
    (hqW : ComputableInPolyTime qW encIn encUnary)
    (hrW : ComputableInPolyTime rW encIn encUnary)
    (hgs : ComputableInPolyTime gs encIn (encList (encOption encGateCode)))
    (hx : ComputableInPolyTime x encIn encBits)
    (hπ : ComputableInPolyTime π encIn encBits) :
    ComputableInPolyTimeWithOracle A
      (fun c => oraclePathRun A (qW c) (rW c) (gs c) (x c) (π c))
      encIn (encProd encBits encBool) := by
  have hcount : ComputableInPolyTime (fun c => (gs c).length) encIn encUnary := by polytime
  have hinit : ComputableInPolyTime (fun c => (gs c, (x c, π c, false))) encIn encPathLoopState :=
    by polytime
  have hiter_ppt := IsOraclePPTOn.iterateWith_of_bounded_growth hcount hinit
    (isOraclePPTOn_pathLoopPopStep hqW hrW) (.const 0)
    fun c st next hnext => length_encPathLoopState_step_le (qW c) (rW c) st next hnext
  have hprog_ppt : IsOraclePPTOn encIn encPathLoopState
      (fun c => OracleComp.interpret ProbOracleComp.query
        (OracleComp.iterate (gs c).length (pathLoopPopStep (qW c) (rW c))
          (gs c, (x c, π c, false)))) := by
    simpa only [OracleComp.interpret_iterate] using hiter_ppt
  have hraw : ComputableInPolyTimeWithOracle A
      (fun c => ([], (gs c).foldl (oraclePathStep A (qW c) (rW c)) (x c, π c, false)))
      encIn encPathLoopState :=
    ⟨fun c => OracleComp.iterate (gs c).length (pathLoopPopStep (qW c) (rW c))
        (gs c, (x c, π c, false)),
     hprog_ppt,
     fun c => iterate_interpret_pathLoopPopStep A (qW c) (rW c) (gs c) (x c, π c, false)⟩
  convert hraw.map (g := fun st : PathLoopState => (st.2.1, st.2.2.2))
    (output := encProd encBits encBool) (by polytime) using 1
  funext c
  unfold oraclePathRun
  rcases (gs c).foldl (oraclePathStep A (qW c) (rW c)) (x c, π c, false) with ⟨s, _, σ⟩
  rfl

private theorem oracleAcceptGap_margin_mem_GapPWithOracle {α : Type} (A : Set (List Bool))
    (enc : α ↪ List Bool) (F : UniformOracleCircuitFamily) :
    let desc (a : α) := F.description 0 (enc a).length
    let gs (a : α) := OracleCircuit.toRealOracleCodes (desc a).width (desc a).instructions
    let X₀ (a : α) := (false :: enc a) ++ List.replicate ((desc a).width - (enc a).length) false
    (fun a : α =>
      2 * oracleAcceptGap A (desc a).queryWidth (desc a).responseWidth (gs a) (X₀ a) -
        (2 : ℤ) ^ oracleHadamardCount (gs a)) ∈
      GapPWithOracle A enc := by
  dsimp only
  open scoped OracleInputSize OracleCircuitDescription in
  let desc (a : α) := F.description 0 (enc a).length
  let qW (a : α) := (desc a).queryWidth
  let rW (a : α) := (desc a).responseWidth
  let W (a : α) := (desc a).width
  let gs (a : α) := OracleCircuit.toRealOracleCodes (W a) (desc a).instructions
  let X₀ (a : α) := (false :: enc a) ++ List.replicate (W a - (enc a).length) false
  let h (a : α) := oracleHadamardCount (gs a)
  have hdesc : ComputableInPolyTime desc enc encOracleCircuitDescription := by
    have := F.computableInPolyTime_description
    have hin : ComputableInPolyTime (fun a : α => OracleInputSize.mk 0 (enc a).length)
        enc encOracleInputSize := by polytime
    exact this.comp hin
  have hqW : ComputableInPolyTime qW enc encUnary := by dsimp [qW]; polytime
  have hrW : ComputableInPolyTime rW enc encUnary := by dsimp [rW]; polytime
  have hW : ComputableInPolyTime W enc encUnary := by dsimp [W]; polytime
  have hgs : ComputableInPolyTime gs enc (encList (encOption encGateCode)) :=
    OracleCircuit.computableInPolyTime_toRealOracleCodes hW (by polytime)
  have hX₀ : ComputableInPolyTime X₀ enc encBits := by
    have hcons : ComputableInPolyTime (fun a : α => false :: enc a) enc encBits :=
      ComputableInPolyTime.bitsCons (.const false)
        (ComputableInPolyTime.encoding_comp ComputableInPolyTime.id')
    have hpad : ComputableInPolyTime
        (fun a : α => List.replicate (W a - (enc a).length) false) enc encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp
        (ComputableInPolyTime.unary_sub' hW (ComputableInPolyTime.encoding_length enc))
    exact ComputableInPolyTime.bitsAppend hcons hpad
  have hh : ComputableInPolyTime h enc encUnary := by
    have hpred : ComputableInPolyTime
        (fun inst : Option GateCode => inst.elim false fun g => g.1)
        (encOption encGateCode) encBool :=
      ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id' (.const false) (by polytime)
    simp only [h, oracleHadamardCount_eq_countP]
    exact ComputableInPolyTime.countPWithInput hgs (hpred.comp (by polytime))
  let encPair2 := encProd (encProd enc encBits) encBits
  have ha2 : ComputableInPolyTime (fun p : (α × List Bool) × List Bool => p.1.1) encPair2 enc := by
    polytime
  have hrun₁ := computableInPolyTimeWithOracle_oraclePathRun A
    (hqW.comp ha2) (hrW.comp ha2) (hgs.comp ha2) (hX₀.comp ha2)
    (by polytime : ComputableInPolyTime (fun p : (α × List Bool) × List Bool => p.1.2)
      encPair2 encBits)
  have hrun₂ := computableInPolyTimeWithOracle_oraclePathRun A
    (hqW.comp ha2) (hrW.comp ha2) (hgs.comp ha2) (hX₀.comp ha2)
    (by polytime : ComputableInPolyTime (fun p : (α × List Bool) × List Bool => p.2)
      encPair2 encBits)
  let pairTerm : (List Bool × Bool) × (List Bool × Bool) → ℤ := fun rr =>
    if rr.1.1 = rr.2.1 ∧ rr.1.1.headD false = true then
      (if rr.1.2 ^^ rr.2.2 then -2 else 2) else 0
  have hpairTerm_pt : ComputableInPolyTime pairTerm
      (encProd (encProd encBits encBool) (encProd encBits encBool)) encIntBin := by
    dsimp only [pairTerm]; fun_prop
  have hT_gap : (fun p : (α × List Bool) × List Bool =>
      pairTerm
        (oraclePathRun A (qW p.1.1) (rW p.1.1) (gs p.1.1) (X₀ p.1.1) p.1.2,
         oraclePathRun A (qW p.1.1) (rW p.1.1) (gs p.1.1) (X₀ p.1.1) p.2)) ∈
      GapPWithOracle A encPair2 :=
    mem_GapPWithOracle_of_polyTime ((hrun₁.prod hrun₂).map hpairTerm_pt)
  have htwoGap : (fun a : α => 2 * oracleAcceptGap A (qW a) (rW a) (gs a) (X₀ a)) ∈
      GapPWithOracle A enc := by
    have hsum := GapPWithOracle.sum_bits_mem
      (GapPWithOracle.sum_bits_mem hT_gap (r := fun p : α × List Bool => h p.1) (by polytime)) hh
    convert hsum using 1
    funext a
    simp only [oracleAcceptGap, Finset.mul_sum, pairTerm]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun π' _ => ?_
    split_ifs <;> rfl
  obtain ⟨f₁, hf₁, f₂, hf₂, htwo_eq⟩ := htwoGap
  have hpow_sharp : (fun a : α => 2 ^ h a) ∈ SharpPWithOracle A enc :=
    mem_SharpPWithOracle_of_polyTime
      ((ComputableInPolyTime.binary_two_pow.comp hh).computableInPolyTimeWithOracle A)
  refine ⟨f₁, hf₁, fun a => f₂ a + 2 ^ h a, SharpPWithOracle.add_mem hf₂ hpow_sharp, fun a => ?_⟩
  dsimp only at htwo_eq ⊢
  rw [htwo_eq a]
  push_cast
  ring

private theorem languageAcceptProb_eq_oracleAcceptGap {α : Type} (A : Set (List Bool))
    (enc : α ↪ List Bool) (F : UniformOracleCircuitFamily) (a : α) :
    let desc := F.description 0 (enc a).length
    let gs := OracleCircuit.toRealOracleCodes desc.width desc.instructions
    let X₀ := (false :: enc a) ++ List.replicate (desc.width - (enc a).length) false
    F.languageAcceptProb A (enc a) =
      (oracleAcceptGap A desc.queryWidth desc.responseWidth gs X₀ : ℝ) /
        2 ^ oracleHadamardCount gs := by
  dsimp only
  set desc := F.description 0 (enc a).length
  set W := desc.width
  set qW := desc.queryWidth
  set rW := desc.responseWidth
  set gs := OracleCircuit.toRealOracleCodes W desc.instructions
  set X₀ := (false :: enc a) ++ List.replicate (W - (enc a).length) false
  have hle_W : (false :: enc a).length ≤ W := by
    have hwf := (F.wellFormed 0 (enc a).length).input_le
    change 2 * 0 + 1 + (enc a).length + desc.quantumInputWidth ≤ W at hwf
    simp only [List.length_cons]
    omega
  have hW_pos : 0 < W := F.width_zero_pos (enc a).length
  have hX₀_eq : List.ofFn (inputState (W + 1) (false :: enc a)) = X₀ := by
    rw [ofFn_inputState (Nat.le_succ_of_le hle_W)]
    simp only [List.length_cons,
      show W + 1 - ((enc a).length + 1) = W - (enc a).length by omega]
    rfl
  have hsim := OracleCircuit.realSimulates_toRealOracleCodes
    (languageOracleTable A qW rW) (F.wellFormed 0 (enc a).length).instructions
  have hprob_real :
      F.languageAcceptProb A (enc a) =
        measureProb
          (Circuit.run
            (OracleCircuit.toCircuit (W + 1) (languageOracleTable A qW rW)
              (gs.map realInstToOracleGate))
            (inputState (W + 1) (false :: enc a)))
          (accepting (W + 1)) := by
    rw [F.languageAcceptProb_eq, F.languageRun_eq, ← Circuit.run,
      inputState_succ hle_W, hsim.run_snoc_false,
      show accepting (W + 1) =
        univ.filter (fun z : Fin (W + 1) → Bool => Fin.init z ∈ accepting W) from
        onesAt_succ (by simpa using hW_pos),
      measureProb_realEncode]
  rw [hprob_real,
    acceptProb_toRealOracleCodes_eq_gap A gs
      (OracleCircuit.wellFormed_toRealOracleCodes (F.wellFormed 0 (enc a).length).instructions)
      (Nat.succ_pos _) (inputState (W + 1) (false :: enc a)),
    hX₀_eq]

/-- **`BQP^A ⊆ PP^A`** [Adleman, DeMarrais and Huang][AdlemanDeMarraisHuang1997],
[Fortnow and Rogers][FortnowRogers1999]: acceptance of a uniform family of quantum oracle circuits
is positivity of `2 * oracleAcceptGap - 2^h ∈ GapPWithOracle A`. -/
theorem BQPWithOracle_subset_PPWithOracle {α : Type} (A : Set (List Bool))
    (enc : α ↪ List Bool) : BQPWithOracle A enc ⊆ PPWithOracle A enc := by
  intro L hL
  obtain ⟨F, hF⟩ := mem_BQPWithOracle.mp hL
  rw [mem_PPWithOracle_iff_exists_GapPWithOracle]
  refine ⟨_, oracleAcceptGap_margin_mem_GapPWithOracle A enc F, fun a => ?_⟩
  have hprob_gap := languageAcceptProb_eq_oracleAcceptGap A enc F a
  dsimp only at hprob_gap ⊢
  set desc := F.description 0 (enc a).length
  set gs := OracleCircuit.toRealOracleCodes desc.width desc.instructions
  set X₀ := (false :: enc a) ++ List.replicate (desc.width - (enc a).length) false
  set gap := oracleAcceptGap A desc.queryWidth desc.responseWidth gs X₀
  have hpos : (0 : ℝ) < 2 ^ oracleHadamardCount gs := by positivity
  refine ⟨fun ha => ?_, fun hgt => ?_⟩
  · have hge := (le_div_iff₀ hpos).mp (hprob_gap ▸ (hF a).1 ha)
    cast_linarith
  · by_contra hna
    have hle := (div_le_iff₀ hpos).mp (hprob_gap ▸ (hF a).2 hna)
    cast_linarith

/-! ### `PSPACE` containment and `TQBF` / `PSPACE`-complete collapse -/

/-- **`BQP^A ⊆ PSPACE` when `A ∈ PSPACE`** [Bernstein and Vazirani][BernsteinVazirani1997]:
follows from `BQP^A ⊆ PP^A` and `PP^A ⊆ PSPACE`. -/
theorem BQPWithOracle_subset_PSPACE {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}
    (hA : A ∈ PSPACE encBits) : BQPWithOracle A enc ⊆ PSPACE enc :=
  (BQPWithOracle_subset_PPWithOracle A enc).trans (PPWithOracle_subset_PSPACE hA)

/-- **Relative to a `PSPACE`-complete oracle, `BQP = PSPACE`.** -/
theorem BQPWithOracle_eq_PSPACE {α : Type} {A : Set (List Bool)}
    (hA : PSPACEComplete encBits A) (enc : α ↪ List Bool) :
    BQPWithOracle A enc = PSPACE enc :=
  (BQPWithOracle_subset_PSPACE hA.1).antisymm
    ((PSPACE_subset_PWithOracle hA.2 enc).trans (PWithOracle_subset_BQPWithOracle A enc))

/-- **Relative to a `PSPACE`-complete oracle, `BPP = PSPACE`.** -/
theorem BPPWithOracle_eq_PSPACE {α : Type} {A : Set (List Bool)}
    (hA : PSPACEComplete encBits A) (enc : α ↪ List Bool) :
    BPPWithOracle A enc = PSPACE enc :=
  ((BPPWithOracle_subset_BQPWithOracle A enc).trans
    (BQPWithOracle_subset_PSPACE hA.1)).antisymm
    ((PSPACE_subset_PWithOracle hA.2 enc).trans (PWithOracle_subset_BPPWithOracle A enc))

/-- **Relative to a `PSPACE`-complete oracle, `BQP = NP`.** -/
theorem BQPWithOracle_eq_NPWithOracle {α : Type} {A : Set (List Bool)}
    (hA : PSPACEComplete encBits A) (enc : α ↪ List Bool) :
    BQPWithOracle A enc = NPWithOracle A enc :=
  (BQPWithOracle_eq_PSPACE hA enc).trans (NPWithOracle_eq_PSPACE hA enc).symm

/-- **Relative to a `PSPACE`-complete oracle, `BPP = BQP`.** -/
theorem BPPWithOracle_eq_BQPWithOracle {α : Type} {A : Set (List Bool)}
    (hA : PSPACEComplete encBits A) (enc : α ↪ List Bool) :
    BPPWithOracle A enc = BQPWithOracle A enc :=
  (BPPWithOracle_eq_PSPACE hA enc).trans (BQPWithOracle_eq_PSPACE hA enc).symm

/-- **Relative to a `PSPACE`-complete oracle, `P = BQP`.** -/
theorem PWithOracle_eq_BQPWithOracle {α : Type} {A : Set (List Bool)}
    (hA : PSPACEComplete encBits A) (enc : α ↪ List Bool) :
    PWithOracle A enc = BQPWithOracle A enc :=
  (PWithOracle_eq_PSPACE hA enc).trans (BQPWithOracle_eq_PSPACE hA enc).symm

/-- **Relative to `TQBF`, `BQP = NP`.** -/
theorem BQPWithOracle_image_TQBF_eq_NPWithOracle {α : Type} (enc : α ↪ List Bool) :
    BQPWithOracle (encQBF '' TQBF) enc = NPWithOracle (encQBF '' TQBF) enc :=
  BQPWithOracle_eq_NPWithOracle image_TQBF_pspaceComplete enc

/-- **Relative to `TQBF`, `BPP = BQP`.** -/
theorem BPPWithOracle_image_TQBF_eq_BQPWithOracle {α : Type} (enc : α ↪ List Bool) :
    BPPWithOracle (encQBF '' TQBF) enc = BQPWithOracle (encQBF '' TQBF) enc :=
  BPPWithOracle_eq_BQPWithOracle image_TQBF_pspaceComplete enc

/-- **There exists an oracle language relative to which `BQP = NP`.** -/
theorem exists_BQPWithOracle_eq_NPWithOracle :
    ∃ A : Set (List Bool), BQPWithOracle A encBits = NPWithOracle A encBits :=
  ⟨_, BQPWithOracle_image_TQBF_eq_NPWithOracle encBits⟩

/-- **There exists an oracle language relative to which `BPP = BQP`.** -/
theorem exists_BPPWithOracle_eq_BQPWithOracle :
    ∃ A : Set (List Bool), BPPWithOracle A encBits = BQPWithOracle A encBits :=
  ⟨_, BPPWithOracle_image_TQBF_eq_BQPWithOracle encBits⟩

end Cslib.Complexity
