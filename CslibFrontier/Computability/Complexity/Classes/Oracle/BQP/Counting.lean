/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Collapse
public import CslibFrontier.Computability.Complexity.Classes.PP.Oracle.Space
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Classical
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.PathSum
import CslibFrontier.Computability.Complexity.Classes.Oracle.QuantumPathSum
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Products
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Counting and space upper bounds for `BQPWithOracle`, and the `PSPACE` collapse

Extending the Feynman path-sum proof of `BQP ⊆ PP ⊆ PSPACE`
([Adleman, DeMarrais and Huang][AdlemanDeMarraisHuang1997],
[Bernstein and Vazirani][BernsteinVazirani1997], [Fortnow and Rogers][FortnowRogers1999]) via
`CslibFrontier/Computability/Complexity/Classes/Oracle/BQP/PathSum.lean` and the shared
quantum-oracle path-sum engine
`CslibFrontier/Computability/Complexity/Classes/Oracle/QuantumPathSum.lean` gives
`BQP^A ⊆ PP^A` (`Cslib.Complexity.BQPWithOracle_subset_PPWithOracle`) and hence
`BQP^A ⊆ PSPACE` whenever `A ∈ PSPACE` (`Cslib.Complexity.BQPWithOracle_subset_PSPACE`).

Instantiating `Cslib.Complexity.instOnesPairGap_mem_GapPWithOracle` places
`2 * oracleAcceptGap - 2^h` in `GapPWithOracle A` and decides acceptance by positivity
(`Cslib.Complexity.mem_PPWithOracle_iff_exists_GapPWithOracle`). Combining with `PP^A ⊆ PSPACE`
for `A ∈ PSPACE` collapses `P^A = BPP^A = BQP^A = NP^A = PSPACE` for every `PSPACE`-complete oracle
`A`, and in particular for `TQBF` ([Baker, Gill and Solovay][BakerGillSolovay1975];
[Arora and Barak][AroraBarak09], Theorem 3.7).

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
* `Cslib.Complexity.BQPWithOracle_eq_PSPACE`, `Cslib.Complexity.BPPWithOracle_eq_PSPACE`:
  collapse to `PSPACE` relative to any `PSPACE`-complete oracle.
* `Cslib.Complexity.exists_BQPWithOracle_eq_NPWithOracle`,
  `Cslib.Complexity.exists_BPPWithOracle_eq_BQPWithOracle`: existence of oracles collapsing
  `BQP^A = NP^A` and `BPP^A = BQP^A` (witnessed by `TQBF`).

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

/-! ### `FP^A` query program and `BQP^A ⊆ PP^A` -/

private def bqpQueryProg (a b : ℕ) (s : List Bool) : WordQueryComp Unit (List Bool × Bool) :=
  if decide (0 < b ∧ a < s.length) && (decodeQueryWord (s.take a)).isSome then
    (fun ans =>
      (if a < s.length then s.take a ++ (s.getD a false ^^ ans) :: s.drop (a + 1) else s,
        false)) <$>
      queryBit ((decodeQueryWord (s.take a)).getD [])
  else pure (s, false)

private theorem interpret_bqpQueryProg (A : Set (List Bool)) (a b : ℕ) (s : List Bool) :
    OracleComp.interpret (m := Id) (languageOracle A) (bqpQueryProg a b s) =
      ((oraclePathStep A a b (s, [], false) none).1, false) := by
  dsimp only [bqpQueryProg, oraclePathStep]
  by_cases h : 0 < b ∧ a < s.length
  · rw [ite_eq_left h]
    simp only [decide_eq_true h, Bool.true_and]
    cases hdec : decodeQueryWord (s.take a) with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure,
        Option.elim_none, Bool.xor_false, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h.2, Option.getD_some, List.set_getElem_self]
      rfl
    | some w =>
      simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, Option.elim_some,
        OracleComp.interpret_map, List.set_eq_take_append_cons_drop]
      change (if a < s.length then
        s.take a ++ (s.getD a false ^^
          OracleComp.interpret (m := Id) (languageOracle A) (queryBit w)) :: s.drop (a + 1)
        else s, false) = _
      rw [interpret_queryBit, ite_eq_left h.2]
  · rw [ite_eq_right h]
    simp only [decide_eq_false h, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      OracleComp.interpret_pure]
    rfl

private theorem length_bqpQueryProg_le (a b : ℕ) (s : List Bool) (res : List Bool × Bool)
    (hres : res ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query (bqpQueryProg a b s))) :
    res.1.length ≤ s.length := by
  dsimp only [bqpQueryProg] at hres
  by_cases h : (decide (0 < b ∧ a < s.length) && (decodeQueryWord (s.take a)).isSome) = true
  · rw [ite_eq_left h, OracleComp.interpret_map] at hres
    obtain ⟨ans, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    split_ifs with ha
    · simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
      omega
    · exact le_rfl
  · rw [ite_eq_right h, OracleComp.interpret_pure] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    exact le_rfl

private theorem isOraclePPTOn_bqpQueryProg {α : Type} {enc : α ↪ List Bool}
    {qW rW : α → ℕ}
    (hqW : ComputableInPolyTime qW enc encUnary)
    (hrW : ComputableInPolyTime rW enc encUnary) :
    IsOraclePPTOn (encProd enc (encProd (encOption encGateCode) encBits)) (encProd encBits encBool)
      (fun p : α × Option GateCode × List Bool =>
        OracleComp.interpret ProbOracleComp.query (bqpQueryProg (qW p.1) (rW p.1) p.2.2)) := by
  have _ : ComputableInPolyTime
      (fun p : α × Option GateCode × List Bool => decodeQueryWord (p.2.2.take (qW p.1)))
      (encProd enc (encProd (encOption encGateCode) encBits)) (encOption encBits) :=
    computableInPolyTime_decodeQueryWord (by realize_ppt)
  have _ := isOraclePPTOn_queryBit (by realize_ppt : ComputableInPolyTime
    (fun p : α × Option GateCode × List Bool => (decodeQueryWord (p.2.2.take (qW p.1))).getD [])
    (encProd enc (encProd (encOption encGateCode) encBits)) encBits)
  have heq (p : α × Option GateCode × List Bool) :
      OracleComp.interpret ProbOracleComp.query (bqpQueryProg (qW p.1) (rW p.1) p.2.2) =
      if decide (0 < rW p.1 ∧ qW p.1 < p.2.2.length) &&
          (decodeQueryWord (p.2.2.take (qW p.1))).isSome then
        (fun ans =>
          (if qW p.1 < p.2.2.length then
            p.2.2.take (qW p.1) ++ (p.2.2.getD (qW p.1) false ^^ ans) :: p.2.2.drop (qW p.1 + 1)
          else p.2.2, false)) <$>
          OracleComp.interpret ProbOracleComp.query
            (queryBit ((decodeQueryWord (p.2.2.take (qW p.1))).getD []))
      else pure (p.2.2, false) := by
    dsimp only [bqpQueryProg]
    split_ifs <;> simp [OracleComp.interpret_map]
  simp only [heq]
  realize_ppt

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
  have hdesc : ComputableInPolyTime desc enc encOracleCircuitDescription :=
    F.computableInPolyTime_description.comp (by realize_ppt :
      ComputableInPolyTime (fun a : α => OracleInputSize.mk 0 (enc a).length)
        enc encOracleInputSize)
  have hqW : ComputableInPolyTime qW enc encUnary := by realize_ppt [qW]
  have hrW : ComputableInPolyTime rW enc encUnary := by realize_ppt [rW]
  have hW : ComputableInPolyTime W enc encUnary := by realize_ppt [W]
  have hgs : ComputableInPolyTime gs enc (encList (encOption encGateCode)) :=
    OracleCircuit.computableInPolyTime_toRealOracleCodes hW (by realize_ppt)
  have hX₀ : ComputableInPolyTime X₀ enc encBits := by realize_ppt [X₀]
  have hh : ComputableInPolyTime h enc encUnary := by
    simpa only [h, oracleHadamardCount_eq_countP, instHadamardCount, id_eq] using
      computableInPolyTime_instHadamardCount (asGate := id) .id' hgs
  have hgap : (fun a : α => oracleAcceptGap A (qW a) (rW a) (gs a) (X₀ a)) ∈
      GapPWithOracle A enc := by
    convert instOnesPairGap_mem_GapPWithOracle (encInst := encOption encGateCode) A id
      (fun a _ s => ((oraclePathStep A (qW a) (rW a) (s, [], false) none).1, false))
      (fun p => bqpQueryProg (qW p.1) (rW p.1) p.2.2) ComputableInPolyTime.id'
      (isOraclePPTOn_bqpQueryProg hqW hrW)
      (fun a _ s res _ hres => length_bqpQueryProg_le (qW a) (rW a) s res hres)
      (fun a _ s _ => interpret_bqpQueryProg A (qW a) (rW a) s)
      hgs hX₀ hX₀ using 2 with a
    exact oracleAcceptGap_eq_instOnesPairGap A (qW a) (rW a) (gs a) (X₀ a)
  have htwoGap : (fun a : α => 2 * oracleAcceptGap A (qW a) (rW a) (gs a) (X₀ a)) ∈
      GapPWithOracle A enc := by
    simpa only [Pi.add_def, two_mul] using GapPWithOracle.add_mem hgap hgap
  have hpow_sharp : (fun a : α => 2 ^ h a) ∈ SharpPWithOracle A enc :=
    mem_SharpPWithOracle_of_polyTime
      ((ComputableInPolyTime.binary_two_pow.comp hh).computableInPolyTimeWithOracle A)
  simpa only [Pi.sub_def, Nat.cast_pow, Nat.cast_ofNat] using
    GapPWithOracle.sub_mem htwoGap (SharpPWithOracle.natCast_mem_GapPWithOracle hpow_sharp)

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
      (inputState (W + 1) (false :: enc a)),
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

/-- **There exists an oracle language relative to which `BQP = NP`.** -/
theorem exists_BQPWithOracle_eq_NPWithOracle :
    ∃ A : Set (List Bool), BQPWithOracle A encBits = NPWithOracle A encBits :=
  ⟨encQBF '' TQBF,
    (BQPWithOracle_eq_PSPACE image_TQBF_pspaceComplete encBits).trans
      (NPWithOracle_eq_PSPACE image_TQBF_pspaceComplete encBits).symm⟩

/-- **There exists an oracle language relative to which `BPP = BQP`.** -/
theorem exists_BPPWithOracle_eq_BQPWithOracle :
    ∃ A : Set (List Bool), BPPWithOracle A encBits = BQPWithOracle A encBits :=
  ⟨encQBF '' TQBF,
    (BPPWithOracle_eq_PSPACE image_TQBF_pspaceComplete encBits).trans
      (BQPWithOracle_eq_PSPACE image_TQBF_pspaceComplete encBits).symm⟩

end Cslib.Complexity
