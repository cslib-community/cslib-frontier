/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (tests)
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Encrypted
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Probability.UniformEmbedding
import CslibFrontier.Probability.Uniform
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import Mathlib.Tactic.NormNum
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# The regime condition in the encrypted PRF bound

This original counterexample uses the existing PRF word games and their adversary classes.
A uniform mode bit chooses whether `0` collides with `00` or `01`. Equalities propagate under
one-block extensions. The observable incomparable pair depends on the mode, and the two
observable pairs cannot both occur on a prefix-free trace.

The outer key is the table of a uniform function on ten-bit inputs. The inner key assigns
random labels to classes, with an injective fallback for duplicate tables. Relabeling gives
a comparison for arbitrary adaptive prefix-free tests, with the label-sampling error included.

At 10,240-bit keys, the three-query composite test has advantage at least 2044/2048.
The two component advantages plus the quadratic birthday term `Q²/(2·|Y|)` in
[BonehShoup2023], v0.6, (6.18), printed p. 232, total at most 1663/2048.
The proof also checks the length, efficiency, query, and extendability conditions of the
concrete bound. Replacing a single level of any family satisfying the asymptotic theorem's
premises preserves those premises, so the same fixed-parameter separation can occur in
an asymptotically secure composition.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM

/-! ## Words and collision classes -/

-- Interpret the numbers 0 through 14 as the binary words of length zero through three,
-- listed in length order. The seven shortest words are the encrypted-PRF inputs.
private def word (i : Fin 15) : List Bool :=
  ![[], [false], [true], [false, false], [false, true], [true, false], [true, true],
    [false, false, false], [false, false, true], [false, true, false], [false, true, true],
    [true, false, false], [true, false, true], [true, true, false], [true, true, true]] i

-- In each mode, collapse one edge below the word 0 and its forced common extensions.
-- The selected edge is 0 → 0b. It also forces the equality 0(!b) ~ 0b(!b).
private def classWord (b : Bool) (w : List Bool) : List Bool :=
  if w == [false, b] || w == [false, b, b] then [false]
  else if w == [false, b, !b] then [false, !b]
  else w

private theorem extendClasses : ∀ b a : Bool, ∀ i j : Fin 7,
    classWord b (word (i.castLE (by decide))) = classWord b (word (j.castLE (by decide))) →
    classWord b (word (i.castLE (by decide)) ++ [a]) =
      classWord b (word (j.castLE (by decide)) ++ [a]) := by
  decide

-- Among distinct nonempty, incomparable words, there is exactly one same-class pair in
-- either mode. The order of the queried words does not matter.
private theorem incomparableClasses : ∀ b : Bool, ∀ i j : Fin 15,
    word i ≠ [] → word j ≠ [] →
    ¬ (word i).IsPrefix (word j) → ¬ (word j).IsPrefix (word i) →
    (classWord b (word i) = classWord b (word j) ↔
      (word i = [false, !b] ∧ word j = [false, b, !b]) ∨
      (word j = [false, !b] ∧ word i = [false, b, !b])) := by
  decide

-- A prefix-free set cannot contain both mode-specific observable pairs.
private theorem incompatiblePairs (query : Set (List Bool))
    (h : InformationTheory.IsPrefixFree query)
    (hfalse : [false, true] ∈ query ∧ [false, false, true] ∈ query)
    (htrue : [false, false] ∈ query ∧ [false, true, false] ∈ query) : False := by
  have hEq := h [false, false] htrue.1 [false, false, true] hfalse.2 ⟨[true], rfl⟩
  exact (by decide : ([false, false] : List Bool) ≠ [false, false, true]) hEq

private theorem wordShort_complete (w : List Bool) (h : w.length ≤ 2) :
    ∃ i : Fin 7, word (i.castLE (by decide)) = w := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · exact ⟨0, rfl⟩
  · exact (by decide : ∀ a : Bool, ∃ i : Fin 7, word (i.castLE (by decide)) = [a]) a
  · exact (by decide : ∀ a b : Bool, ∃ i : Fin 7, word (i.castLE (by decide)) = [a, b]) a b
  · simp at h

private theorem word_complete (w : List Bool) (h : w.length ≤ 3) :
    ∃ i, word i = w := by
  by_cases hshort : w.length ≤ 2
  · obtain ⟨i, hi⟩ := wordShort_complete w hshort
    exact ⟨i.castLE (by decide), hi⟩
  · have hthree : w.length = 3 := by omega
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hthree
    exact (by decide : ∀ a b c : Bool, ∃ i, word i = [a, b, c]) a b c

private theorem classWord_extendable (mode : Bool) :
    PRF.IsBlockExtendableOn (fun _ => 1)
      (PRF.boundedBlockWordValid (fun _ => 1) (fun _ => 2)) (fun _ => classWord mode) := by
  intro key left right block hl hr hb heq
  obtain ⟨i, hi⟩ := wordShort_complete left
    (by simpa using (PRF.boundedBlockWordValid_spec.mp hl).2)
  obtain ⟨j, hj⟩ := wordShort_complete right
    (by simpa using (PRF.boundedBlockWordValid_spec.mp hr).2)
  obtain ⟨a, hblock⟩ : ∃ a, block = [a] := by
    rcases block with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hb
    · exact ⟨a, rfl⟩
    · simp at hb
  subst block
  subst left right
  exact extendClasses mode a i j heq

-- This is a statement about any fixed prefix-free set of valid queries, not just a
-- particular choice of a delimiter. A probabilistic transcript comparison is separate.
private theorem noBoth (query : Set (List Bool)) (h : InformationTheory.IsPrefixFree query)
    (hvalid : ∀ w ∈ query, w ≠ [] ∧ w.length ≤ 3) :
    ¬ (∀ b : Bool, ∃ u ∈ query, ∃ v ∈ query,
      u ≠ v ∧ classWord b u = classWord b v) := by
  have hit (b : Bool) (hex : ∃ u ∈ query, ∃ v ∈ query,
      u ≠ v ∧ classWord b u = classWord b v) :
      [false, !b] ∈ query ∧ [false, b, !b] ∈ query := by
    obtain ⟨u, hu, v, hv, hn, heq⟩ := hex
    obtain ⟨i, rfl⟩ := word_complete u (hvalid u hu).2
    obtain ⟨j, rfl⟩ := word_complete v (hvalid v hv).2
    have hpre : ¬ (word i).IsPrefix (word j) := fun hp => hn (h _ hu _ hv hp)
    have hrev : ¬ (word j).IsPrefix (word i) := fun hp => hn (h _ hv _ hu hp).symm
    rcases (incomparableClasses b i j (hvalid _ hu).1 (hvalid _ hv).1 hpre hrev).mp heq with
      ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact ⟨hi ▸ hu, hj ▸ hv⟩
    · exact ⟨hj ▸ hv, hi ▸ hu⟩
  intro hex
  exact incompatiblePairs query h (hit false (hex false)) (hit true (hex true))

-- Every fixed prefix-free set misses at least one of the two equally likely modes.
/-! ## Adaptive prefix-free traces -/

private def extendedValid := PRF.nonemptyBlockWordValid (fun _ => 1) (fun _ => 3) 0

private def validQueries (log : List (List Bool)) : Set (List Bool) :=
  {w | w ∈ log ∧ extendedValid w = true}

private theorem validQueries_domain (log : List (List Bool)) :
    ∀ w ∈ validQueries log, w ≠ [] ∧ w.length ≤ 3 := by
  rintro w ⟨_, hw⟩
  obtain ⟨hpos, _, hcap⟩ := PRF.nonemptyBlockWordValid_spec.mp hw
  exact ⟨List.ne_nil_of_length_pos hpos, hcap⟩

private theorem validQueries_prefixFree {log : List (List Bool)}
    (h : WordPrefixFree extendedValid log) :
    InformationTheory.IsPrefixFree (validQueries log) := by
  intro u hu v hv hp
  by_contra hn
  exact h u hu.1 hu.2 v hv.1 hv.2 hn hp

private def modeHit (log : List (List Bool)) (mode : Bool) : Prop :=
  ∃ u ∈ validQueries log, ∃ v ∈ validQueries log, u ≠ v ∧ classWord mode u = classWord mode v

-- If a random mode is still hidden after the reference run, the entire adaptive trace
-- observes its equal-word-class pair with probability at most one half.
open Classical in
private theorem reference_trace_hit_le_half {α : Type} {program : WordOracleComp Unit α} {w : ℕ}
    (h : IsPrefixFreeOn extendedValid w program) (oracle : List Bool → List Bool)
    (hbad : ∀ m, extendedValid m = false → oracle m = [])
    (hlen : ∀ m, extendedValid m = true → (oracle m).length = w) :
    ((wordQueryRunDist oracle program).bind fun result =>
      (PMF.uniformOfFintype Bool).map fun b => decide (modeHit result.2 b)) true ≤
      (1 / 2 : ENNReal) := by
  apply Probability.PMF.bind_apply_le_on_support
  intro result hresult
  have hNoBoth := noBoth (validQueries result.2)
    (validQueries_prefixFree (h oracle hbad hlen result hresult))
    (validQueries_domain result.2)
  simp only [PMF.map, Function.comp_def, Probability.PMF.uniformOfFintype_bool_bind_apply]
  by_cases ht : modeHit result.2 true <;> by_cases hf : modeHit result.2 false
  · exact (hNoBoth (fun b => by cases b <;> assumption)).elim
  all_goals simp [ht, hf, PMF.pure_apply, one_div]

private def labeledOracle {I Y : Type} (index : List Bool → I) (label : Y → List Bool)
    (table : I → Y) (query : List Bool) : List Bool :=
  if extendedValid query then label (table (index query)) else []

-- The relabeling may depend on the log being evaluated. This is a pointwise equality
-- of the two sampled trace laws on every log where both index maps are injective.
open Classical in
private theorem trace_eq_of_injective_relabeling {I Y α : Type} [Fintype I] [Fintype Y]
    [Nonempty (I ↪ Y)]
    (referenceIndex classIndex : List Bool → I) (label : Y → List Bool)
    (program : WordOracleComp Unit α) (result : α × List (List Bool))
    (href : Set.InjOn referenceIndex (validQueries result.2))
    (hclass : Set.InjOn classIndex (validQueries result.2)) :
    ((PMF.uniformOfFintype (I ↪ Y)).bind fun table =>
      wordQueryRunDist (labeledOracle referenceIndex label table) program) result =
    ((PMF.uniformOfFintype (I ↪ Y)).bind fun table =>
      wordQueryRunDist (labeledOracle classIndex label table) program) result := by
  let S := validQueries result.2
  have hfinite : S.Finite := result.2.toFinset.finite_toSet.subset fun w hw =>
    List.mem_toFinset.mpr hw.1
  let _ : Finite S := hfinite.to_subtype
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun w : S => classIndex w)
    (fun w : S => referenceIndex w) (fun a b h => Subtype.ext (hclass a.property b.property h))
    (fun a b h => Subtype.ext (href a.property b.property h))
  let relabel : Equiv.Perm (I ↪ Y) := σ.symm.embeddingCongr (Equiv.refl Y)
  have hunif : (PMF.uniformOfFintype (I ↪ Y)).map relabel =
      PMF.uniformOfFintype (I ↪ Y) :=
    PMF.uniformOfFintype_map_equiv relabel
  conv_rhs => rw [← hunif, PMF.bind_map]
  simp only [PMF.bind_apply, Function.comp_def]
  apply tsum_congr
  intro table
  congr 1
  apply wordQueryRunDist_apply_eq_of_agree
  intro query hquery
  by_cases hvalid : extendedValid query = true
  · have hindex := hσ (⟨query, hquery, hvalid⟩ : S)
    simp [labeledOracle, hvalid, relabel, hindex, Function.Embedding.congr]
  · simp [labeledOracle, hvalid]

private noncomputable def labeledTrace {I Y α : Type} [Fintype I] [Fintype Y]
    [DecidableEq I] [DecidableEq Y] [Nonempty (I ↪ Y)]
    (index : List Bool → I) (label : Y → List Bool) (program : WordOracleComp Unit α) :
    PMF (α × List (List Bool)) :=
  (PMF.uniformOfFintype (I ↪ Y)).bind fun table =>
    wordQueryRunDist (labeledOracle index label table) program

private noncomputable def withMode {α : Type} (trace : Bool → PMF α) : PMF (Bool × α) :=
  (PMF.uniformOfFintype Bool).bind fun b => (trace b).map (b, ·)

private theorem withMode_map_snd {α : Type} (trace : Bool → PMF α) :
    (withMode trace).map Prod.snd = (PMF.uniformOfFintype Bool).bind trace := by
  simp only [withMode, PMF.map_bind, PMF.map_comp, Function.comp_def]
  change (PMF.uniformOfFintype Bool).bind (fun b => (trace b).map id) = _
  simp only [PMF.map_id]

-- Choosing a hidden mode and assigning uniformly permuted labels to its classes
-- changes the joint mode-and-trace law by at most one half.
open Classical in
private theorem adaptive_trace_closeTo {I Y α : Type} [Fintype I] [Fintype Y]
    [DecidableEq I] [DecidableEq Y] [Nonempty (I ↪ Y)] {w : ℕ}
    {program : WordOracleComp Unit α} (h : IsPrefixFreeOn extendedValid w program)
    (referenceIndex : List Bool → I) (classIndex : Bool → List Bool → I)
    (label : Y → List Bool) (hlen : ∀ i, (label i).length = w)
    (href : Set.InjOn referenceIndex {m | extendedValid m = true})
    (hclass : ∀ b log, ¬ modeHit log b → Set.InjOn (classIndex b) (validQueries log)) :
    CloseTo (withMode fun _ => labeledTrace referenceIndex label program)
      (withMode fun b => labeledTrace (classIndex b) label program) (1 / 2) := by
  let bad : Set (Bool × (α × List (List Bool))) := {p | modeHit p.2.2 p.1}
  have hclose := CloseTo.of_le_off_event
    (μ := withMode fun _ => labeledTrace referenceIndex label program)
    (ν := withMode fun b => labeledTrace (classIndex b) label program) bad ?_
  · apply hclose.mono
    let mark : Bool × (α × List (List Bool)) → Bool := fun p => decide (p ∈ bad)
    have hmass : (withMode fun _ => labeledTrace referenceIndex label program).toOuterMeasure bad =
        ((withMode fun _ => labeledTrace referenceIndex label program).map mark) true := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      congr 1
      ext p
      simp [mark]
    rw [hmass]
    have htrace : ((withMode fun _ => labeledTrace referenceIndex label program).map mark) =
        (labeledTrace referenceIndex label program).bind fun result =>
          (PMF.uniformOfFintype Bool).map fun b => decide (modeHit result.2 b) := by
      simp only [withMode, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
      exact PMF.bind_comm _ _ _
    rw [htrace, labeledTrace, PMF.bind_bind]
    apply PMF.bind_apply_le_on_support
    intro table _
    exact reference_trace_hit_le_half h (labeledOracle referenceIndex label table)
      (fun m hm => by simp [labeledOracle, hm])
      (fun m hm => by simp [labeledOracle, hm, hlen])
  · rintro ⟨b, result⟩ hb
    simp only [withMode, PMF.map, Function.comp_def, PMF.bind_pair_apply, labeledTrace]
    rw [trace_eq_of_injective_relabeling referenceIndex (classIndex b) label program result
      (href.mono fun _ hm => hm.2) (hclass b result.2 hb)]

private theorem classWord_length_le (mode : Bool) {input : List Bool} (h : input.length ≤ 3) :
    (classWord mode input).length ≤ 3 := by
  unfold classWord
  split
  · decide
  · split
    · exact (by decide : (2 : ℕ) ≤ 3)
    · exact h

private def wordIndex : List Bool → Fin 15
  | [] => 0
  | [false] => 1
  | [true] => 2
  | [false, false] => 3
  | [false, true] => 4
  | [true, false] => 5
  | [true, true] => 6
  | [false, false, false] => 7
  | [false, false, true] => 8
  | [false, true, false] => 9
  | [false, true, true] => 10
  | [true, false, false] => 11
  | [true, false, true] => 12
  | [true, true, false] => 13
  | [true, true, true] => 14
  | _ => 0

private theorem word_wordIndex {input : List Bool} (h : input.length ≤ 3) :
    word (wordIndex input) = input := by
  obtain ⟨i, rfl⟩ := word_complete input h
  exact (by decide : ∀ j : Fin 15, word (wordIndex (word j)) = word j) i

-- Consequently, hiding the mode leaves an all-event statistical gap of at most one
-- half for every adaptive prefix-free test of these finite oracles.
private theorem binary_class_trace_closeTo
    {Y α : Type} [Fintype Y] [DecidableEq Y] [Nonempty (Fin 15 ↪ Y)]
    {w : ℕ} {program : WordOracleComp Unit α} (h : IsPrefixFreeOn extendedValid w program)
    (label : Y → List Bool)
    (hlen : ∀ i, (label i).length = w) :
    CloseTo (withMode fun _ => labeledTrace wordIndex label program)
      (withMode fun b => labeledTrace (wordIndex ∘ classWord b) label program) (1 / 2) := by
  apply adaptive_trace_closeTo h _ _ _ hlen
  · intro x hx y hy hxy
    have hx' := (PRF.nonemptyBlockWordValid_spec.mp hx).2.2
    have hy' := (PRF.nonemptyBlockWordValid_spec.mp hy).2.2
    rw [← word_wordIndex hx', ← word_wordIndex hy', hxy]
  · intro b log hmiss x hx y hy hxy
    by_contra hne
    apply hmiss
    refine ⟨x, hx, y, hy, hne, ?_⟩
    change wordIndex (classWord b x) = wordIndex (classWord b y) at hxy
    rw [← word_wordIndex (classWord_length_le b (validQueries_domain log x hx).2),
      ← word_wordIndex (classWord_length_le b (validQueries_domain log y hy).2), hxy]

private noncomputable def randomFunctionTrace {Y α : Type} [Fintype Y] [Nonempty Y]
    (label : Y → List Bool) (program : WordOracleComp Unit α) : PMF (α × List (List Bool)) :=
  (PMF.uniformOfFintype (Fin 15 → Y)).bind fun table =>
    wordQueryRunDist (labeledOracle wordIndex label table) program

-- The independent-label reference is within an explicit birthday error of the
-- injective-label reference. Postprocessing preserves this bound for the whole adaptive trace.
open Classical in
private theorem class_trace_closeTo_randomFunction {Y α : Type} [Fintype Y] [DecidableEq Y]
    [Nonempty Y] [Nonempty (Fin 15 ↪ Y)]
    {w : ℕ} {program : WordOracleComp Unit α} (h : IsPrefixFreeOn extendedValid w program)
    (label : Y → List Bool) (hlen : ∀ i, (label i).length = w) :
    CloseTo
      ((withMode fun b => labeledTrace (wordIndex ∘ classWord b) label program).map Prod.snd)
      (randomFunctionTrace label program)
      (1 / 2 + ENNReal.ofReal (((15 * (15 - 1) : ℕ) : ℝ) / (2 * Fintype.card Y))) := by
  have hcard : Fintype.card (Fin 15) ≤ Fintype.card Y :=
    Fintype.card_le_of_embedding (Classical.choice (inferInstance : Nonempty (Fin 15 ↪ Y)))
  have hjoint := (binary_class_trace_closeTo h label hlen).symm.map Prod.snd
  have hmarginal (μ : PMF (α × List (List Bool))) :
      ((withMode fun _ => μ).map Prod.snd) = μ := by
    rw [withMode_map_snd, PMF.bind_const]
  rw [hmarginal] at hjoint
  refine hjoint.trans ?_
  have hdist := closeTo_of_dist_le_ofReal (dist_uniform_embedding_to_fun hcard)
  simpa only [labeledTrace, randomFunctionTrace, PMF.bind_map, Function.comp_def, Fintype.card_fin]
    using hdist.bind_left (fun table =>
      wordQueryRunDist (labeledOracle wordIndex label table) program)

/-! ## Sampling the keyed functions -/

private def innerKeyData (width : ℕ) (key : List Bool) :
    Bool × (Fin 15 → BitString width) :=
  let tape := key.take (1 + 15 * width)
  ((tape.take 1).headD false, BitString.block (BitString.ofList (15 * width) (tape.drop 1)))

private theorem innerKeyData_uniform {n width : ℕ} (h : 1 + 15 * width ≤ n) :
    (BitString.uniformList n).map (innerKeyData width) =
      PMF.uniformOfFintype (Bool × (Fin 15 → BitString width)) := by
  unfold innerKeyData
  change ((BitString.uniformList n).map
    ((fun tape => ((tape.take 1).headD false,
      BitString.block (BitString.ofList (15 * width) (tape.drop 1)))) ∘
      List.take (1 + 15 * width))) = _
  rw [← PMF.map_comp, BitString.uniformList_take h,
    BitString.uniformList_map_split 1 (15 * width) (fun first rest =>
      (first.headD false, BitString.block (BitString.ofList (15 * width) rest)))]
  have hbit : BitString.uniformList 1 = (PMF.uniformOfFintype Bool).map (fun b => [b]) := by
    rw [BitString.uniformList_succ 0, BitString.uniformList_zero]
    simp
    rfl
  have htail (b : Bool) : (BitString.uniformList (15 * width)).map
      (fun rest => (b, BitString.block (BitString.ofList (15 * width) rest))) =
      (PMF.uniformOfFintype (Fin 15 → BitString width)).map (b, ·) := by
    rw [← BitString.uniformList_blocks, PMF.map_comp]
    rfl
  simp only [hbit, PMF.bind_map, Function.comp_def, List.headD_cons, htail]
  exact PMF.uniformOfFintype_prod _ _

private def outerKeyTable (width : ℕ) (key : List Bool) (x : BitString width) :
    BitString width :=
  BitString.ofList width (BitString.listRow width (BitString.equivFin width x) key)

private theorem outerKeyTable_uniform (width : ℕ) :
    (BitString.uniformList (2 ^ width * width)).map (outerKeyTable width) =
      PMF.uniformOfFintype (BitString width → BitString width) :=
  BitString.uniformList_map_listRow_equiv (BitString.equivFin width) width

private def repairTable {Y : Type} [DecidableEq Y] (fallback : Fin 15 ↪ Y)
    (table : Fin 15 → Y) : Fin 15 ↪ Y :=
  if ht : (List.ofFn table).Nodup then ⟨table, List.nodup_ofFn.mp ht⟩ else fallback

private theorem repairTable_apply_of_injective {Y : Type} [DecidableEq Y] (fallback : Fin 15 ↪ Y)
    {table : Fin 15 → Y} (ht : Function.Injective table) :
    (repairTable fallback table : Fin 15 → Y) = table := by
  rw [repairTable, dite_eq_left (List.nodup_ofFn.mpr ht)]
  rfl

private theorem repaired_table_closeTo_uniform_embedding {Y : Type} [Fintype Y] [Nonempty Y]
    [DecidableEq Y] [Nonempty (Fin 15 ↪ Y)] (fallback : Fin 15 ↪ Y) :
    CloseTo
      ((PMF.uniformOfFintype (Fin 15 → Y)).map fun t => (repairTable fallback t : Fin 15 → Y))
      ((PMF.uniformOfFintype (Fin 15 ↪ Y)).map fun (e : Fin 15 ↪ Y) => (e : Fin 15 → Y))
      (ENNReal.ofReal (((15 * (15 - 1) : ℕ) : ℝ) / (2 * Fintype.card Y)) +
        ENNReal.ofReal (((15 * (15 - 1) : ℕ) : ℝ) / (2 * Fintype.card Y))) := by
  let μ := PMF.uniformOfFintype (Fin 15 → Y)
  let bad : Set (Fin 15 → Y) := {t | ¬ Function.Injective t}
  have hbad : μ.toOuterMeasure bad ≤
      ENNReal.ofReal (((15 * (15 - 1) : ℕ) : ℝ) / (2 * Fintype.card Y)) := by
    rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top μ bad)]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [μ, bad, Fintype.card_fin] using prob_not_injective_uniform_le (Fin 15) Y)
  have hrepair : CloseTo (μ.map fun t => (repairTable fallback t : Fin 15 → Y)) μ
      (μ.toOuterMeasure bad) := by
    have hhop := Interactive.CloseTo.bind_of_eq_on μ
      (fun t => PMF.pure (repairTable fallback t : Fin 15 → Y)) PMF.pure bad
      (fun t _ ht => congrArg PMF.pure (repairTable_apply_of_injective fallback
        (not_not.mp ht)))
    simpa only [PMF.map, Function.comp_def, PMF.bind_pure] using hhop
  have hc := Fintype.card_le_of_embedding fallback
  have hinj := (closeTo_of_dist_le_ofReal (dist_uniform_embedding_to_fun hc)).symm
  simpa only [Fintype.card_fin] using (hrepair.mono hbad).trans hinj

private def repairedHash (width : ℕ) (fallback : Fin 15 ↪ BitString width)
    (key input : List Bool) : List Bool :=
  let data := innerKeyData width key
  List.ofFn (repairTable fallback data.2 (wordIndex (classWord data.1 input)))

private theorem repairedHash_extendable (width : ℕ) (fallback : Fin 15 ↪ BitString width) :
    PRF.IsBlockExtendableOn (fun _ => 1)
      (PRF.boundedBlockWordValid (fun _ => 1) (fun _ => 2)) (repairedHash width fallback) := by
  intro key left right block hl hr hb heq
  unfold repairedHash at heq ⊢
  dsimp only at heq ⊢
  generalize innerKeyData width key = data at heq ⊢
  generalize repairTable fallback data.2 = table at heq ⊢
  have hi : wordIndex (classWord data.1 left) = wordIndex (classWord data.1 right) := by
    apply table.injective
    simpa only [BitString.ofList_ofFn] using congrArg (BitString.ofList width) heq
  have hleft := classWord_length_le data.1
    ((PRF.boundedBlockWordValid_spec.mp hl).2.trans (by decide))
  have hright := classWord_length_le data.1
    ((PRF.boundedBlockWordValid_spec.mp hr).2.trans (by decide))
  have hclass : classWord data.1 left = classWord data.1 right := by
    rw [← word_wordIndex hleft, ← word_wordIndex hright, hi]
  have hext := classWord_extendable data.1 (key := key) hl hr hb hclass
  exact congrArg (fun input => List.ofFn (table (wordIndex input))) hext

private theorem repairedHash_trace_closeTo {n width : ℕ} {α : Type}
    (fallback : Fin 15 ↪ BitString width) (hn : 1 + 15 * width ≤ n)
    {program : WordOracleComp Unit α} (h : IsPrefixFreeOn extendedValid width program) :
    CloseTo
      ((BitString.uniformList n).bind fun key =>
        wordQueryRunDist
          (fun q => if extendedValid q then repairedHash width fallback key q else []) program)
      (randomFunctionTrace (List.ofFn (n := width)) program)
      (1 / 2 + 3 * ENNReal.ofReal (((15 * (15 - 1) : ℕ) : ℝ) /
        (2 * Fintype.card (BitString width)))) := by
  let : Nonempty (Fin 15 ↪ BitString width) := ⟨fallback⟩
  let run (mode : Bool) (table : Fin 15 → BitString width) :=
    wordQueryRunDist (labeledOracle (wordIndex ∘ classWord mode) List.ofFn table) program
  let finish (data : Bool × (Fin 15 → BitString width)) :=
    run data.1 (repairTable fallback data.2)
  have hkeyed : ((BitString.uniformList n).bind fun key =>
      wordQueryRunDist (fun q => if extendedValid q then repairedHash width fallback key q else [])
        program) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (PMF.uniformOfFintype (Fin 15 → BitString width)).bind
          (fun table => run b (repairTable fallback table)) := by
    calc _ = (BitString.uniformList n).bind (finish ∘ innerKeyData width) := by
           apply congrArg ((BitString.uniformList n).bind ·)
           funext key
           unfold Function.comp finish run
           apply congrArg (fun oracle => wordQueryRunDist oracle program)
           funext q
           unfold labeledOracle repairedHash Function.comp
           split <;> rfl
      _ = _ := by
        rw [← PMF.bind_map, innerKeyData_uniform hn, ← PMF.uniformOfFintype_prod, PMF.bind_bind]
        simp only [PMF.bind_map, Function.comp_def, finish]
  have hlabels : ((withMode fun b => labeledTrace (wordIndex ∘ classWord b) (List.ofFn (n := width))
      program).map Prod.snd) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (PMF.uniformOfFintype (Fin 15 ↪ BitString width)).bind
          (fun table => run b table) := by
    rw [withMode_map_snd]
    rfl
  have hfixed (b : Bool) := (repaired_table_closeTo_uniform_embedding fallback).bind_left (run b)
  have hmix := CloseTo.bind_right (PMF.uniformOfFintype Bool) (fun b _ => hfixed b)
  simp only [PMF.bind_map, Function.comp_def] at hmix
  rw [← hkeyed, ← hlabels] at hmix
  have hclose := hmix.trans (class_trace_closeTo_randomFunction h (List.ofFn (n := width)) fun _ =>
    List.length_ofFn)
  convert hclose using 1
  rw [show (3 : ENNReal) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
  ac_rfl

/-! ## Separation in the word games -/

private def compositeCollisionTest (width : ℕ) : OracleDistinguisher := fun _ _ => do
  let a ← List.take width <$> ProbOracleComp.query ((), [false])
  let b ← List.take width <$> ProbOracleComp.query ((), [false, false])
  let c ← List.take width <$> ProbOracleComp.query ((), [false, true])
  pure (a == b || a == c)

private theorem repairedHash_collision (width : ℕ) (fallback : Fin 15 ↪ BitString width)
    (key : List Bool) :
    repairedHash width fallback key [false] =
      repairedHash width fallback key [false, (innerKeyData width key).1] := by
  unfold repairedHash
  dsimp only
  generalize (innerKeyData width key).1 = b
  have h : ∀ b : Bool, classWord b [false] = classWord b [false, b] := by decide
  rw [h b]

private theorem compositeCollisionTest_real (width n : ℕ)
    (fallback : Fin 15 ↪ BitString width) (outer : List Bool → List Bool → List Bool) :
    ProbComp.eval (PRF.hashThenPRFWordRealGame id
      (PRF.boundedBlockWordValid (fun _ => 1) (fun _ => 2))
      (fun _ => repairedHash width fallback) outer (compositeCollisionTest width) n) =
      PMF.pure true := by
  simp only [PRF.hashThenPRFWordRealGame, compositeCollisionTest, ProbComp.eval_bind,
    ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
  have hvalid w (hlen : (w : List Bool).length ≤ 2) :
      PRF.boundedBlockWordValid (fun _ => 1) (fun _ => 2) n w = true :=
    PRF.boundedBlockWordValid_spec.mpr ⟨by simp, hlen⟩
  simp only [hvalid [false] (by decide), hvalid [false, false] (by decide),
    hvalid [false, true] (by decide), ite_true, PRF.hashThenPRF, id_eq, BitString.eval_sampleList]
  trans (BitString.uniformList n).bind (fun _ =>
    (BitString.uniformList n).bind fun _ => PMF.pure true)
  swap
  · simp only [PMF.bind_const]
  apply congrArg (PMF.bind _)
  funext hashKey
  apply congrArg (PMF.bind _)
  funext prfKey
  have h := repairedHash_collision width fallback hashKey
  rcases hm : (innerKeyData width hashKey).1 with _ | _
  · simp only [hm] at h
    rw [← h]
    simp
  · simp only [hm] at h
    rw [← h]
    simp

private theorem compositeCollisionTest_ideal (width n : ℕ) :
    (ProbComp.eval (PRF.hashThenPRFWordIdealRun (fun _ => width)
      (PRF.boundedBlockWordValid (fun _ => 1) (fun _ => 2))
      (compositeCollisionTest width) (n, []))).map Prod.fst =
    (BitString.uniformList width).bind fun a =>
      (BitString.uniformList width).bind fun b =>
        (BitString.uniformList width).bind fun c => PMF.pure (a == b || a == c) := by
  have hvalid w (hlen : (w : List Bool).length ≤ 2) :
      PRF.boundedBlockWordValid (fun _ => 1) (fun _ => 2) n w = true :=
    PRF.boundedBlockWordValid_spec.mpr ⟨by simp, hlen⟩
  simp only [PRF.hashThenPRFWordIdealRun, compositeCollisionTest, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_map, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_map, StateT.run_pure]
  have hlookup (a b : List Bool) :
      List.lookup [false, true] [([false, false], b), ([false], a)] = none := rfl
  simp only [PMF.map, StateT.run, cachedRandomFunctionOracle, cachedSamplerOracle,
    hvalid [false] (by decide), ↓reduceIte, memoize, List.lookup_nil, bind_pure_comp,
    Functor.map_map, hvalid [false, false] (by decide), hvalid [false, true] (by decide),
    bind_map_left, List.lookup_singleton, List.cons_beq_cons, BEq.rfl, List.beq_nil_eq,
    List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, hlookup, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbComp.eval_map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  have ht t (h : t ∈ (BitString.uniformList width).support) : t.take width = t :=
    List.take_of_length_le (BitString.length_of_mem_support_uniformList h).le
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a ha => ?_
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b hb => ?_
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_
  rw [ht a ha, ht b hb, ht c hc]

private theorem compositeCollisionTest_ideal_apply_le (width n : ℕ) :
    ((ProbComp.eval (PRF.hashThenPRFWordIdealRun (fun _ => width)
      (PRF.boundedBlockWordValid (fun _ => 1) (fun _ => 2))
      (compositeCollisionTest width) (n, []))).map Prod.fst) true ≤
        (1 : ENNReal) / 2 ^ width + 1 / 2 ^ width := by
  rw [compositeCollisionTest_ideal]
  let μ := BitString.uniformList width
  apply Cslib.Probability.PMF.bind_apply_le_on_support μ
  intro a _
  have heq : (μ.bind (fun b => PMF.pure (a == b))) true = μ a := by
    simp only [beq_eq_decide]
    exact Cslib.Probability.PMF.bind_pure_decide_eq_apply_true μ a
  refine (Cslib.Probability.PMF.bind_apply_le_add_on_support μ
    (f := fun b => μ.bind fun c => PMF.pure (a == b || a == c))
    (g₁ := fun b => PMF.pure (a == b))
    (g₂ := fun _ => μ.bind fun c => PMF.pure (a == c)) true (fun b _ => ?_)).trans ?_
  · cases a == b <;> simp
  · rw [PMF.bind_const, heq]
    exact add_le_add (BitString.uniformList_apply_le width a)
      (BitString.uniformList_apply_le width a)

private theorem compositeCollisionTest_advantage_ge (width n : ℕ)
    (fallback : Fin 15 ↪ BitString width) (outer : List Bool → List Bool → List Bool) :
    1 - 2 / (2 : ℝ) ^ width ≤
      (Game.advantage
        (ProbComp.eval (PRF.hashThenPRFWordRealGame id
          (PRF.boundedBlockWordValid (fun _ => 1) (fun _ => 2))
          (fun _ => repairedHash width fallback) outer (compositeCollisionTest width) n))
        ((ProbComp.eval (PRF.hashThenPRFWordIdealRun (fun _ => width)
          (PRF.boundedBlockWordValid (fun _ => 1) (fun _ => 2))
          (compositeCollisionTest width) (n, []))).map Prod.fst) : ℝ) := by
  rw [compositeCollisionTest_real, Game.coe_advantage_pure_true_left]
  apply sub_le_sub_left
  have hpow : (2 : ENNReal) ^ width ≠ 0 := by positivity
  have hterm : (1 : ENNReal) / 2 ^ width ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.one_ne_top hpow
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hterm, hterm⟩)
    (compositeCollisionTest_ideal_apply_le width n)
  simpa only [ENNReal.toReal_add hterm hterm, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, ← add_div, one_add_one_eq_two] using h

private def outerWord (width : ℕ) (key query : List Bool) : List Bool :=
  List.ofFn (outerKeyTable width key (BitString.ofList width query))

private theorem outerKeyTable_prfGame_eq (width : ℕ) (A : OracleDistinguisher) :
    ProbComp.eval (prfRealGame (fun _ => width) (outerWord width) A (2 ^ width * width)) =
    ProbComp.eval (prfIdealGame (fun _ => width) (fun _ => width) A (2 ^ width * width)) := by
  simp only [prfRealGame, prfIdealGame, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_uniform]
  let run (table : BitString width → BitString width) :=
    ProbComp.eval ((A (2 ^ width * width) []).run fun request =>
      pure (randomFunctionOracle width table request.2))
  change ((BitString.uniformList (2 ^ width * width)).bind (run ∘ outerKeyTable width)) = _
  rw [← PMF.bind_map, outerKeyTable_uniform]

private theorem repairedHash_realGame_closeTo {n width : ℕ}
    (fallback : Fin 15 ↪ BitString width) (hn : 1 + 15 * width ≤ n)
    {A : OracleDistinguisher} (h : IsPrefixFreeOn extendedValid width (A n [])) :
    CloseTo
      (ProbComp.eval (prfRealGameOn (fun _ => extendedValid) (repairedHash width fallback) A n))
      ((randomFunctionTrace (List.ofFn (n := width)) (A n [])).map Prod.fst)
      (1 / 2 + 3 * ENNReal.ofReal (((15 * (15 - 1) : ℕ) : ℝ) /
        (2 * Fintype.card (BitString width)))) := by
  have hclose := (repairedHash_trace_closeTo fallback hn h).map Prod.fst
  simp only [PMF.map_bind, map_fst_wordQueryRunDist] at hclose
  simpa only [prfRealGameOn, prfOracleOn, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbOracleComp.eval_run, ProbComp.eval_pure] using hclose

private theorem word_wordIndex_of_valid {input : List Bool} (h : extendedValid input = true) :
    word (wordIndex input) = input :=
  word_wordIndex (PRF.nonemptyBlockWordValid_spec.mp h).2.2

private def extendedWordCodec (width : ℕ) :
    OracleCodec Unit {i : Fin 15 // extendedValid (word i) = true} (fun _ => BitString width) where
  encodeQuery i := ((), word i.val)
  decodeQuery req := if h : extendedValid req.2 = true then
    some ⟨wordIndex req.2, by simpa only [word_wordIndex_of_valid h] using h⟩ else none
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, input⟩ ⟨i, hi⟩
    by_cases h : extendedValid input = true
    · simp only [h, dite_true, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq, true_and]
      constructor
      · intro heq
        rw [← heq, word_wordIndex_of_valid h]
      · intro heq
        subst input
        exact (by decide : ∀ i : Fin 15, wordIndex (word i) = i) i
    · simp only [h, dite_false, reduceCtorEq, false_iff, Prod.mk.injEq, true_and]
      exact fun heq => h (heq ▸ hi)
  encodeReply _ := ⟨List.ofFn, List.ofFn_injective⟩

private theorem extendedWordCodec_valid (width : ℕ) (input : List Bool) :
    extendedValid input = ((extendedWordCodec width).decodeQuery ((), input)).isSome := by
  cases h : extendedValid input <;> simp [extendedWordCodec, h]

private theorem randomFunctionTrace_output_eq_idealGameOn (n width : ℕ) (A : OracleDistinguisher) :
    ((randomFunctionTrace (List.ofFn (n := width)) (A n [])).map Prod.fst) =
      ProbComp.eval (prfIdealGameOn (fun _ => extendedValid) (fun _ => width) A n) := by
  rw [prfIdealGameOn, eval_prfIdealGameOn_eq_eager_of_codec (extendedWordCodec width)
    (extendedWordCodec_valid width) (fun _ => rfl) (A n [])]
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_comp
    (R := BitString width) (g := Subtype.val) Subtype.val_injective, PMF.bind_map]
  simp only [randomFunctionTrace, PMF.map_bind, map_fst_wordQueryRunDist,
    OracleCodec.run_adapt, ProbOracleComp.eval_run, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun table => ?_)
  congr 1
  funext req
  rcases req with k | ⟨⟨⟩, input⟩
  · rfl
  · by_cases h : extendedValid input = true <;>
      simp [OracleComp.sumHandler, OracleCodec.wordOracle, extendedWordCodec, labeledOracle, h]

private def fallbackTen : Fin 15 ↪ BitString 10 :=
  (Fin.castLEEmb (by decide : 15 ≤ 2 ^ 10)).trans (BitString.equivFin 10).symm.toEmbedding

-- Compare the two reduction advantages plus the birthday term with the composite advantage.
private def EncryptedPointwiseComparison (level : ℕ)
    (digest outLen : ℕ → ℕ) (valid extended : ℕ → List Bool → Bool)
    (hash outer : List Bool → List Bool → List Bool)
    (outerTest innerTest test : OracleDistinguisher) : Prop :=
    (Game.advantage
      (ProbComp.eval (prfRealGame digest outer outerTest level))
      (ProbComp.eval (prfIdealGame digest outLen outerTest level)) : ℝ) +
      (Game.advantage
        (ProbComp.eval (prfRealGameOn extended hash innerTest level))
        (ProbComp.eval (prfIdealGameOn extended digest innerTest level)) : ℝ) +
      (3 : ℝ) ^ 2 / 2 / 2 ^ digest level <
    (Game.advantage
      (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid (fun _ => hash) outer test level))
      ((ProbComp.eval (PRF.hashThenPRFWordIdealRun outLen valid test (level, []))).map
        Prod.fst) : ℝ)

-- The outer advantage is zero. Even allowing the inner reduction unlimited
-- adaptive prefix-free queries, its advantage plus the birthday term is too small.
private theorem no_pointwise_bound_with_prefixFree_witnesses
    (outer inner : OracleDistinguisher)
    (hinner : IsPrefixFreeOn extendedValid 10 (inner (2 ^ 10 * 10) [])) :
    EncryptedPointwiseComparison (2 ^ 10 * 10) (fun _ => 10) (fun _ => 10)
      (PRF.boundedBlockWordValid (fun _ => 1) (fun _ => 2)) (fun _ => extendedValid)
      (repairedHash 10 fallbackTen) (outerWord 10) outer inner (compositeCollisionTest 10) := by
  unfold EncryptedPointwiseComparison
  let : Nonempty (Fin 15 ↪ BitString 10) := ⟨fallbackTen⟩
  have hkey : 1 + 15 * 10 ≤ 2 ^ 10 * 10 := by decide
  have hi := repairedHash_realGame_closeTo (A := inner) fallbackTen hkey hinner
  rw [randomFunctionTrace_output_eq_idealGameOn] at hi
  have hfin : (1 / 2 + 3 * ENNReal.ofReal
      (((15 * (15 - 1) : ℕ) : ℝ) / (2 * Fintype.card (BitString 10)))) ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num),
      ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top⟩
  have hone := hi ({true} : Set Bool)
  have htwo := hi.symm ({true} : Set Bool)
  simp only [PMF.toOuterMeasure_apply_singleton] at hone htwo
  have hupper := Game.advantage_le_of_apply_le hfin hone htwo
  have hnum : (1 / 2 + 3 * ENNReal.ofReal
      (((15 * (15 - 1) : ℕ) : ℝ) / (2 * Fintype.card (BitString 10)))).toReal =
        (1 : ℝ) / 2 + 315 / 2 ^ 10 := by
    rw [ENNReal.toReal_add (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num))
      (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal, BitString.card]
  rw [hnum] at hupper
  have hlower := compositeCollisionTest_advantage_ge 10 (2 ^ 10 * 10) fallbackTen (outerWord 10)
  have ho := outerKeyTable_prfGame_eq 10 outer
  have zeroGain {real ideal : Game} (heq : real = ideal) :
      (Game.advantage real ideal : ℝ) = 0 := by
    subst real
    simp only [Game.advantage_self, NNReal.coe_zero]
  have hnums : (0 : ℝ) + (1 / 2 + 315 / 2 ^ 10) + 3 ^ 2 / 2 / 2 ^ 10 < 1 - 2 / 2 ^ 10 := by
    norm_num
  have hsum := add_le_add_left (add_le_add (zeroGain ho).le hupper) ((3 : ℝ) ^ 2 / 2 / 2 ^ 10)
  have hlt := lt_of_le_of_lt hsum (lt_of_lt_of_le hnums hlower)
  exact hlt

/-! ## Concrete side conditions -/

private theorem compositeCollisionTest_queryBound (width n : ℕ) :
    (compositeCollisionTest width n []).IsQueryBounded 3 := by
  unfold compositeCollisionTest
  refine ProbOracleComp.isCostBounded_query_map_bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_map_bind fun _ => ?_
  exact ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0

private theorem compositeCollisionTest_isOraclePPT (width : ℕ) :
    IsOraclePPT encBool (compositeCollisionTest width) := by
  unfold compositeCollisionTest
  realize_ppt

private def wordSnapshot (cap : ℕ) (input : List Bool) : Fin cap → Option Bool :=
  fun i => input[i.val]?

private def wordSnapshotRead {cap : ℕ} (snapshot : Fin cap → Option Bool) : List Bool :=
  (List.ofFn snapshot).filterMap id

private theorem wordSnapshotRead_eq_take (cap : ℕ) (input : List Bool) :
    wordSnapshotRead (wordSnapshot cap input) = input.take cap := by
  induction cap generalizing input with
  | zero => simp [wordSnapshotRead]
  | succ cap ih =>
    cases input with
    | nil =>
      simp [wordSnapshotRead, wordSnapshot, List.ofFn_succ]
    | cons bit rest =>
      simp [wordSnapshotRead, wordSnapshot, List.ofFn_succ, ← ih rest]
      rfl

private theorem computableInPolyTime_wordSnapshot (cap : ℕ) :
    ComputableInPolyTime (wordSnapshot cap) encBits (encPi (encOption encBool)) :=
  ComputableInPolyTime.pi fun i => by realize_ppt [wordSnapshot]

private theorem wordIndex_classWord_take (mode : Bool) (input : List Bool) :
    wordIndex (classWord mode (input.take 4)) = wordIndex (classWord mode input) := by
  rcases input with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  all_goals simp [classWord, wordIndex, List.take]

private theorem computableInPolyTime_repairedHash (width : ℕ)
    (fallback : Fin 15 ↪ BitString width) :
    ComputableInPolyTime (fun p : List Bool × List Bool => repairedHash width fallback p.1 p.2)
      (encProd encBits encBits) encBits := by
  let cap := 1 + 15 * width
  have hkey := (computableInPolyTime_wordSnapshot cap).comp (.fst encBits encBits)
  have hquery := (computableInPolyTime_wordSnapshot 4).comp (.snd encBits encBits)
  let evaluate (p : (Fin cap → Option Bool) × (Fin 4 → Option Bool)) :=
    repairedHash width fallback (wordSnapshotRead p.1) (wordSnapshotRead p.2)
  have hp := (ComputableInPolyTime.of_finite (encOut := encBits) evaluate).comp (hkey.prod hquery)
  have heq : evaluate ∘ (fun p : List Bool × List Bool =>
      (wordSnapshot cap p.1, wordSnapshot 4 p.2)) = fun p =>
        repairedHash width fallback p.1 p.2 := by
    funext p
    simp only [Function.comp_def, evaluate, wordSnapshotRead_eq_take, repairedHash]
    have hdata : innerKeyData width (p.1.take cap) = innerKeyData width p.1 := by
      simp only [innerKeyData, cap, List.take_take, min_self]
    rw [hdata, wordIndex_classWord_take]
  exact heq ▸ hp

-- The fixed-width evaluators and the three-query test meet the concrete
-- bound's side conditions at this parameter.
private theorem pointwise_counterexample_premises :
    let n := 2 ^ 10 * 10
    let width : ℕ → ℕ := fun _ => 1
    let cap : ℕ → ℕ := fun _ => 2
    let digest : ℕ → ℕ := fun _ => 10
    let valid := PRF.boundedBlockWordValid width cap
    let PF := repairedHash 10 fallbackTen
    let F := outerWord 10
    let A := compositeCollisionTest 10
    ComputableInPolyTime width encUnary encUnary ∧
    ComputableInPolyTime cap encUnary encUnary ∧
    ComputableInPolyTime digest encUnary encUnary ∧
    ComputableInPolyTime (fun p : List Bool × List Bool => PF p.1 p.2)
      (encProd encBits encBits) encBits ∧
    (∀ key msg, key.length = n → valid n msg = true → (PF key msg).length = digest n) ∧
    (∀ key msg, key.length = n → msg.length = digest n → (F key msg).length ≤ digest n) ∧
    PRF.IsBlockExtendableOn width valid PF ∧
    IsOraclePPT encBool A ∧ (A n []).IsQueryBounded 3 := by
  exact ⟨.const 1, .const 2, .const 10,
    computableInPolyTime_repairedHash 10 fallbackTen,
    fun _ _ _ _ => List.length_ofFn, fun _ _ _ _ => List.length_ofFn.le,
    repairedHash_extendable 10 fallbackTen, compositeCollisionTest_isOraclePPT 10,
    compositeCollisionTest_queryBound 10 _⟩

/-! ## Changing a single security parameter -/

private theorem outerKeyTable_take (width : ℕ) (key : List Bool) (query : BitString width) :
    outerKeyTable width (key.take (2 ^ width * width)) query = outerKeyTable width key query := by
  funext i
  let row := (BitString.equivFin width query).val
  have hrow : row < 2 ^ width := (BitString.equivFin width query).isLt
  have hi : row * width + i.val < 2 ^ width * width := by
    have h := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hrow)
    rw [Nat.succ_mul] at h
    exact (Nat.add_lt_add_left i.isLt (row * width)).trans_le h
  simp only [outerKeyTable, BitString.ofList, BitString.getD_listRow i.isLt,
    List.getD_eq_getElem?_getD]
  exact congrArg (fun value => value.getD false) (List.getElem?_take_of_lt hi)

private theorem computableInPolyTime_sampledOuter :
    ComputableInPolyTime (fun p : List Bool × List Bool => outerWord 10 p.1 p.2)
      (encProd encBits encBits) encBits := by
  let cap := 2 ^ 10 * 10
  have hkey := (computableInPolyTime_wordSnapshot cap).comp (.fst encBits encBits)
  have hquery := (computableInPolyTime_wordSnapshot 10).comp (.snd encBits encBits)
  let evaluate (p : (Fin cap → Option Bool) × (Fin 10 → Option Bool)) :=
    (outerWord 10) (wordSnapshotRead p.1) (wordSnapshotRead p.2)
  have hp := (ComputableInPolyTime.of_finite (encOut := encBits) evaluate).comp (hkey.prod hquery)
  have heq : evaluate ∘ (fun p : List Bool × List Bool =>
      (wordSnapshot cap p.1, wordSnapshot 10 p.2)) = fun p => outerWord 10 p.1 p.2 := by
    funext p
    simp only [Function.comp_def, evaluate, wordSnapshotRead_eq_take, outerWord, cap,
      BitString.ofList_take, outerKeyTable_take]
  exact heq ▸ hp

open Filter

private def replaceAt {α : Type} (level : ℕ) (value : α) (schedule : ℕ → α) (n : ℕ) : α :=
  if n = level then value else schedule n

private def replaceFamilyAt (level : ℕ) (replacement family : List Bool → List Bool → List Bool)
    (key query : List Bool) : List Bool :=
  replaceAt level (replacement key query) (fun _ => family key query) key.length

private theorem computableInPolyTime_replaceFamilyAt {level : ℕ}
    {replacement family : List Bool → List Bool → List Bool}
    (hnew : ComputableInPolyTime (fun p : List Bool × List Bool => replacement p.1 p.2)
      (encProd encBits encBits) encBits)
    (hold : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun p : List Bool × List Bool =>
      replaceFamilyAt level replacement family p.1 p.2) (encProd encBits encBits) encBits := by
  realize_ppt [replaceFamilyAt, replaceAt]

private theorem eval_prfRealGameOn_congr_atKeyLength
    {n : ℕ} {valid valid' : ℕ → List Bool → Bool}
    {family family' : List Bool → List Bool → List Bool} (A : OracleDistinguisher)
    (hValid : valid n = valid' n) (hFamily : ∀ key, key.length = n → family key = family' key) :
    ProbComp.eval (prfRealGameOn valid family A n) =
      ProbComp.eval (prfRealGameOn valid' family' A n) := by
  simp only [prfRealGameOn, ProbComp.eval_bind, BitString.eval_sampleList]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
  simp only [prfOracleOn, hValid, hFamily key (BitString.length_of_mem_support_uniformList hkey)]

private theorem pseudorandomFunctionOver_replaceAt
    {inLen outLen : ℕ → ℕ} {family replacement : List Bool → List Bool → List Bool}
    (h : PseudorandomFunctionOver inLen outLen family)
    (level newIn newOut : ℕ)
    (hnew : ComputableInPolyTime (fun p : List Bool × List Bool => replacement p.1 p.2)
      (encProd encBits encBits) encBits)
    (hwidth : ∀ key query, key.length = level → query.length = newIn →
      (replacement key query).length = newOut) :
    PseudorandomFunctionOver (replaceAt level newIn inLen) (replaceAt level newOut outLen)
      (replaceFamilyAt level replacement family) := by
  refine ⟨computableInPolyTime_replaceFamilyAt hnew h.polyTime, ?_, ?_⟩
  · intro key query hq
    by_cases hk : key.length = level
    · simp only [replaceAt, ite_eq_left hk] at hq
      simpa only [replaceFamilyAt, replaceAt, ite_eq_left hk] using hwidth key query hk hq
    · simp only [replaceAt, ite_eq_right hk] at hq
      simpa only [replaceFamilyAt, replaceAt, ite_eq_right hk] using h.length_eq key query hq
  · intro A ha
    apply negligible_of_eventually_le (h.secure A ha)
    filter_upwards [eventually_gt_atTop level] with n hn
    have hn' := ne_of_gt hn
    have hin : replaceAt level newIn inLen n = inLen n := by
      simp only [replaceAt, ite_eq_right hn']
    have hout : replaceAt level newOut outLen n = outLen n := by
      simp only [replaceAt, ite_eq_right hn']
    have hreal := eval_prfRealGameOn_congr_atKeyLength (n := n) A
      (valid := fun m q => q.length == replaceAt level newIn inLen m)
      (family := replaceFamilyAt level replacement family)
      (valid' := fun m q => q.length == inLen m) (family' := family)
      (congrArg (fun i (q : List Bool) => q.length == i) hin)
      (fun key hk => by
        funext q
        simp only [replaceFamilyAt, replaceAt, hk, ite_eq_right hn'])
    have hideal := congrArg₂
      (fun i o => ProbComp.eval (prfIdealGame (fun _ => i) (fun _ => o) A n)) hin hout
    rw [eval_prfRealGameOn_length_eq, eval_prfRealGameOn_length_eq] at hreal
    exact (congrArg₂ Game.advantage hreal hideal).le

private def maskLevel (level : ℕ) (A : OracleDistinguisher) : OracleDistinguisher :=
  fun n aux => if n = level then pure false else A n aux

private theorem isPrefixFreeOraclePPT_maskLevel {level : ℕ}
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    {newValid : List Bool → Bool} {newOut : ℕ} {A : OracleDistinguisher}
    (hA : IsPrefixFreeOraclePPT (replaceAt level newValid valid)
      (replaceAt level newOut outLen) A) :
    IsPrefixFreeOraclePPT valid outLen (maskLevel level A) := by
  refine ⟨?_, ?_⟩
  · have hppt := hA.1
    realize_ppt [maskLevel]
  · intro n
    by_cases hn : n = level
    · intro oracle _ _ result hresult
      simp only [maskLevel, ite_eq_left hn, wordQueryRunDist_pure,
        PMF.mem_support_pure_iff] at hresult
      subst result
      intro query hquery
      exact (List.not_mem_nil hquery).elim
    · simpa only [replaceAt, maskLevel, ite_eq_right hn] using hA.2 n

private theorem prefixFreePseudorandomFunctionOn_replaceAt
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    {family replacement : List Bool → List Bool → List Bool}
    (h : PrefixFreePseudorandomFunctionOn valid outLen family)
    (level : ℕ) (newValid : List Bool → Bool) (newOut : ℕ)
    (hnew : ComputableInPolyTime (fun p : List Bool × List Bool => replacement p.1 p.2)
      (encProd encBits encBits) encBits)
    (hwidth : ∀ key query, key.length = level → newValid query = true →
      (replacement key query).length = newOut) :
    PrefixFreePseudorandomFunctionOn (replaceAt level newValid valid)
      (replaceAt level newOut outLen) (replaceFamilyAt level replacement family) := by
  refine ⟨computableInPolyTime_replaceFamilyAt hnew h.polyTime, ?_, ?_⟩
  · intro key query hq
    by_cases hk : key.length = level
    · simp only [replaceAt, ite_eq_left hk] at hq
      simpa only [replaceFamilyAt, replaceAt, ite_eq_left hk] using hwidth key query hk hq
    · simp only [replaceAt, ite_eq_right hk] at hq
      simpa only [replaceFamilyAt, replaceAt, ite_eq_right hk] using h.length_eq key query hq
  · intro A ha
    apply negligible_of_eventually_le
      (h.secure (maskLevel level A) (isPrefixFreeOraclePPT_maskLevel ha))
    filter_upwards [eventually_gt_atTop level] with n hn
    have hn' := ne_of_gt hn
    have hreal := eval_prfRealGameOn_congr_atKeyLength (n := n) A
      (valid := replaceAt level newValid valid) (family := replaceFamilyAt level replacement family)
      (valid' := valid) (family' := family) (by simp only [replaceAt, ite_eq_right hn'])
      (fun key hk => by
        funext q
        simp only [replaceFamilyAt, replaceAt, hk, ite_eq_right hn'])
    rw [hreal]
    simp only [prfRealGameOn, prfIdealGameOn, replaceAt, maskLevel, ite_eq_right hn', le_refl]

private abbrev badLevel : ℕ := 2 ^ 10 * 10

private theorem eval_prfRealGameOn_replaceFamilyAt_eq (level : ℕ)
    (newValid : List Bool → Bool) (valid : ℕ → List Bool → Bool)
    (replacement family : List Bool → List Bool → List Bool) (A : OracleDistinguisher) :
    ProbComp.eval (prfRealGameOn (replaceAt level newValid valid)
      (replaceFamilyAt level replacement family) A level) =
      ProbComp.eval (prfRealGameOn (fun _ => newValid) replacement A level) := by
  exact eval_prfRealGameOn_congr_atKeyLength A (by simp only [replaceAt, ite_true])
    (fun key hk => by
      funext q
      simp only [replaceFamilyAt, replaceAt, hk, ite_true])

private theorem eval_prfRealGame_replaceFamilyAt_eq (level newIn : ℕ) (inLen : ℕ → ℕ)
    (replacement family : List Bool → List Bool → List Bool) (A : OracleDistinguisher) :
    ProbComp.eval (prfRealGame (replaceAt level newIn inLen)
      (replaceFamilyAt level replacement family) A level) =
      ProbComp.eval (prfRealGame (fun _ => newIn) replacement A level) := by
  rw [← eval_prfRealGameOn_length_eq, ← eval_prfRealGameOn_length_eq (fun _ => newIn)]
  have hin : replaceAt level newIn inLen level = newIn := by simp only [replaceAt, ite_true]
  exact eval_prfRealGameOn_congr_atKeyLength A
    (congrArg (fun i (q : List Bool) => q.length == i) hin)
    (fun key hk => by
      funext q
      simp only [replaceFamilyAt, replaceAt, hk, ite_true])

private theorem eval_prfIdealGame_replaceAt_eq (level newIn newOut : ℕ) (inLen outLen : ℕ → ℕ)
    (A : OracleDistinguisher) :
    ProbComp.eval (prfIdealGame (replaceAt level newIn inLen) (replaceAt level newOut outLen)
      A level) =
      ProbComp.eval (prfIdealGame (fun _ => newIn) (fun _ => newOut) A level) := by
  have hin : replaceAt level newIn inLen level = newIn := by simp only [replaceAt, ite_true]
  have hout : replaceAt level newOut outLen level = newOut := by simp only [replaceAt, ite_true]
  exact congrArg₂ (fun i o => ProbComp.eval (prfIdealGame (fun _ => i) (fun _ => o) A level))
    hin hout

private theorem eval_hashThenPRFWordRealGame_replaceAt_eq (level : ℕ)
    (newValid valid : ℕ → List Bool → Bool)
    (replacementHash hash replacementOuter outer : List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) :
    ProbComp.eval (PRF.hashThenPRFWordRealGame id (replaceAt level (newValid level) valid)
      (fun _ => replaceFamilyAt level replacementHash hash)
      (replaceFamilyAt level replacementOuter outer) A level) =
      ProbComp.eval (PRF.hashThenPRFWordRealGame id newValid
        (fun _ => replacementHash) replacementOuter A level) := by
  simp only [PRF.hashThenPRFWordRealGame, id_eq, ProbComp.eval_bind, BitString.eval_sampleList]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun hashKey hhashKey => ?_
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun outerKey houterKey => ?_
  simp only [PRF.hashThenPRF, replaceFamilyAt, replaceAt,
    BitString.length_of_mem_support_uniformList hhashKey,
    BitString.length_of_mem_support_uniformList houterKey, ite_true]

private theorem boundedBlockWordValid_replaceAt (level : ℕ) (width cap : ℕ → ℕ) :
    PRF.boundedBlockWordValid (replaceAt level 1 width) (replaceAt level 2 cap) =
      replaceAt level (PRF.boundedBlockWordValid (fun _ => 1) (fun _ => 2) level)
        (PRF.boundedBlockWordValid width cap) := by
  funext n w
  by_cases hn : n = level
  · simp only [PRF.boundedBlockWordValid, replaceAt, ite_eq_left hn]
  · simp only [PRF.boundedBlockWordValid, replaceAt, ite_eq_right hn]

private theorem nonemptyBlockWordValid_replaceAt (level : ℕ) (width cap : ℕ → ℕ) :
    PRF.nonemptyBlockWordValid (replaceAt level 1 width) (fun n => replaceAt level 2 cap n + 1) =
      replaceAt level extendedValid (PRF.nonemptyBlockWordValid width (fun n => cap n + 1)) := by
  funext n w
  by_cases hn : n = level
  · simp only [extendedValid, PRF.nonemptyBlockWordValid, PRF.boundedBlockWordValid,
      replaceAt, ite_eq_left hn]
  · simp only [PRF.nonemptyBlockWordValid, PRF.boundedBlockWordValid,
      replaceAt, ite_eq_right hn]

private theorem computableInPolyTime_replaceWidth (level value : ℕ) {width : ℕ → ℕ}
    (h : ComputableInPolyTime width encUnary encUnary) :
    ComputableInPolyTime (replaceAt level value width) encUnary encUnary := by
  realize_ppt [replaceAt]

private theorem extendable_replaceAt {width cap : ℕ → ℕ}
    {hash : List Bool → List Bool → List Bool}
    (h : PRF.IsBlockExtendableOn width (PRF.boundedBlockWordValid width cap) hash) :
    PRF.IsBlockExtendableOn (replaceAt badLevel 1 width)
      (PRF.boundedBlockWordValid (replaceAt badLevel 1 width) (replaceAt badLevel 2 cap))
      (replaceFamilyAt badLevel (repairedHash 10 fallbackTen) hash) := by
  intro key left right block hl hr hb heq
  rw [boundedBlockWordValid_replaceAt] at hl hr
  by_cases hk : key.length = badLevel
  · simp only [replaceAt, replaceFamilyAt, ite_eq_left hk] at hl hr hb heq ⊢
    exact repairedHash_extendable 10 fallbackTen (key := key) hl hr hb heq
  · simp only [replaceAt, replaceFamilyAt, ite_eq_right hk] at hl hr hb heq ⊢
    exact h (key := key) hl hr hb heq

open scoped NNReal in
private theorem patchedEncryptedPrfPremises {width cap digest outLen : ℕ → ℕ}
    {hash outer : List Bool → List Bool → List Bool}
    (hPF : PrefixFreePseudorandomFunctionOn
      (PRF.nonemptyBlockWordValid width (fun n => cap n + 1)) digest hash)
    (hOuter : PseudorandomFunctionOver digest outLen outer)
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hCap : ComputableInPolyTime cap encUnary encUnary)
    (hExtend : PRF.IsBlockExtendableOn width (PRF.boundedBlockWordValid width cap) hash)
    (hEmpty : ∀ key, (hash key []).length = digest key.length)
    (hDigestSpace : Negligible (fun n => ((2 : ℝ≥0) ^ digest n)⁻¹)) :
    let width' := replaceAt badLevel 1 width
    let cap' := replaceAt badLevel 2 cap
    let digest' := replaceAt badLevel 10 digest
    let outLen' := replaceAt badLevel 10 outLen
    let hash' := replaceFamilyAt badLevel (repairedHash 10 fallbackTen) hash
    let outer' := replaceFamilyAt badLevel (outerWord 10) outer
    PrefixFreePseudorandomFunctionOn
      (PRF.nonemptyBlockWordValid width' (fun n => cap' n + 1)) digest' hash' ∧
    PseudorandomFunctionOver digest' outLen' outer' ∧
    ComputableInPolyTime width' encUnary encUnary ∧
    ComputableInPolyTime cap' encUnary encUnary ∧
    PRF.IsBlockExtendableOn width' (PRF.boundedBlockWordValid width' cap') hash' ∧
    (∀ key, (hash' key []).length = digest' key.length) ∧
    Negligible (fun n => ((2 : ℝ≥0) ^ digest' n)⁻¹) := by
  intro width' cap' digest' outLen' hash' outer'
  refine ⟨?_, ?_, computableInPolyTime_replaceWidth _ _ hWidth,
    computableInPolyTime_replaceWidth _ _ hCap, extendable_replaceAt hExtend, ?_, ?_⟩
  · have hdom : PRF.nonemptyBlockWordValid width' (fun n => cap' n + 1) =
        replaceAt badLevel extendedValid (PRF.nonemptyBlockWordValid width (fun n => cap n + 1)) :=
      nonemptyBlockWordValid_replaceAt badLevel width cap
    rw [hdom]
    exact prefixFreePseudorandomFunctionOn_replaceAt hPF badLevel extendedValid 10
      (computableInPolyTime_repairedHash 10 fallbackTen) (fun _ _ _ _ => List.length_ofFn)
  · exact pseudorandomFunctionOver_replaceAt hOuter badLevel 10 10
      computableInPolyTime_sampledOuter (fun _ _ _ _ => List.length_ofFn)
  · intro key
    by_cases hk : key.length = badLevel
    · simp only [hash', digest', replaceFamilyAt, replaceAt, ite_eq_left hk, repairedHash,
        List.length_ofFn]
    · simpa only [hash', digest', replaceFamilyAt, replaceAt, ite_eq_right hk] using hEmpty key
  · apply negligible_of_eventually_le hDigestSpace
    filter_upwards [eventually_gt_atTop badLevel] with n hn
    simp only [digest', replaceAt, ite_eq_right (ne_of_gt hn), le_refl]

private theorem eval_prfIdealGameOn_replaceAt_eq (level newOut : ℕ)
    (newValid : List Bool → Bool) (valid : ℕ → List Bool → Bool)
    (outLen : ℕ → ℕ) (A : OracleDistinguisher) :
    ProbComp.eval (prfIdealGameOn (replaceAt level newValid valid) (replaceAt level newOut outLen)
      A level) =
      ProbComp.eval (prfIdealGameOn (fun _ => newValid) (fun _ => newOut) A level) := by
  simp only [prfIdealGameOn, replaceAt, ite_true]

private theorem eval_hashThenPRFWordIdealRun_replaceAt_eq (level newOut : ℕ)
    (newValid valid : ℕ → List Bool → Bool)
    (outLen : ℕ → ℕ) (A : OracleDistinguisher) :
    ProbComp.eval (PRF.hashThenPRFWordIdealRun (replaceAt level newOut outLen)
      (replaceAt level (newValid level) valid) A (level, [])) =
      ProbComp.eval (PRF.hashThenPRFWordIdealRun (fun _ => newOut) newValid
        A (level, [])) := by
  simp only [PRF.hashThenPRFWordIdealRun, replaceAt, ite_true]

private theorem encryptedPointwiseComparison_replaceAt_iff (level : ℕ)
    (width cap digest outLen : ℕ → ℕ)
    (hash outer : List Bool → List Bool → List Bool)
    (outerTest innerTest test : OracleDistinguisher) :
    EncryptedPointwiseComparison level (replaceAt level 10 digest) (replaceAt level 10 outLen)
        (PRF.boundedBlockWordValid (replaceAt level 1 width) (replaceAt level 2 cap))
        (PRF.nonemptyBlockWordValid (replaceAt level 1 width)
          (fun n => replaceAt level 2 cap n + 1))
        (replaceFamilyAt level (repairedHash 10 fallbackTen) hash)
        (replaceFamilyAt level (outerWord 10) outer) outerTest innerTest test ↔
      EncryptedPointwiseComparison level (fun _ => 10) (fun _ => 10)
        (PRF.boundedBlockWordValid (fun _ => 1) (fun _ => 2)) (fun _ => extendedValid)
        (repairedHash 10 fallbackTen) (outerWord 10) outerTest innerTest test := by
  unfold EncryptedPointwiseComparison
  rw [boundedBlockWordValid_replaceAt, nonemptyBlockWordValid_replaceAt,
    eval_prfRealGame_replaceFamilyAt_eq level 10 digest (outerWord 10) outer outerTest,
    eval_prfIdealGame_replaceAt_eq level 10 10 digest outLen outerTest,
    eval_prfRealGameOn_replaceFamilyAt_eq level extendedValid _
      (repairedHash 10 fallbackTen) hash innerTest,
    eval_prfIdealGameOn_replaceAt_eq level 10 extendedValid _ digest innerTest,
    eval_hashThenPRFWordRealGame_replaceAt_eq level
      (PRF.boundedBlockWordValid (fun _ => 1) (fun _ => 2)) _ (repairedHash 10 fallbackTen)
      hash (outerWord 10) outer test,
    eval_hashThenPRFWordIdealRun_replaceAt_eq level 10
      (PRF.boundedBlockWordValid (fun _ => 1) (fun _ => 2)) _ outLen test]
  simp only [replaceAt, ite_true]

private theorem isPrefixFreeOn_replaceAt_iff (level : ℕ)
    (width cap digest : ℕ → ℕ) (innerTest : OracleDistinguisher) :
    IsPrefixFreeOn
        (PRF.nonemptyBlockWordValid (replaceAt level 1 width)
          (fun n => replaceAt level 2 cap n + 1) level)
        (replaceAt level 10 digest level) (innerTest level []) ↔
      IsPrefixFreeOn extendedValid 10 (innerTest level []) := by
  rw [nonemptyBlockWordValid_replaceAt]
  simp only [replaceAt, ite_true]

-- Specialize the abstract transport after proving the equality of games.
private theorem patchedEncryptedPrf_separation
    (width cap digest outLen : ℕ → ℕ)
    (hash outer : List Bool → List Bool → List Bool)
    (outerTest innerTest : OracleDistinguisher)
    (hinner : IsPrefixFreeOn
        (PRF.nonemptyBlockWordValid (replaceAt (2 ^ 10 * 10) 1 width)
          (fun n => replaceAt (2 ^ 10 * 10) 2 cap n + 1) (2 ^ 10 * 10))
        (replaceAt (2 ^ 10 * 10) 10 digest (2 ^ 10 * 10)) (innerTest (2 ^ 10 * 10) [])) :
    EncryptedPointwiseComparison (2 ^ 10 * 10)
      (replaceAt (2 ^ 10 * 10) 10 digest) (replaceAt (2 ^ 10 * 10) 10 outLen)
      (PRF.boundedBlockWordValid (replaceAt (2 ^ 10 * 10) 1 width)
        (replaceAt (2 ^ 10 * 10) 2 cap))
      (PRF.nonemptyBlockWordValid (replaceAt (2 ^ 10 * 10) 1 width)
        (fun n => replaceAt (2 ^ 10 * 10) 2 cap n + 1))
      (replaceFamilyAt (2 ^ 10 * 10) (repairedHash 10 fallbackTen) hash)
      (replaceFamilyAt (2 ^ 10 * 10) (outerWord 10) outer)
      outerTest innerTest (compositeCollisionTest 10) :=
  (encryptedPointwiseComparison_replaceAt_iff (2 ^ 10 * 10) width cap digest outLen
    hash outer outerTest innerTest (compositeCollisionTest 10)).mpr
    (no_pointwise_bound_with_prefixFree_witnesses outerTest innerTest
      ((isPrefixFreeOn_replaceAt_iff (2 ^ 10 * 10) width cap digest innerTest).mp hinner))

-- Any admissible baseline yields an asymptotically secure composition whose
-- three-query test violates the coefficient-one comparison at one parameter.
open scoped NNReal in
private theorem encryptedPrf_indistinguishable_with_pointwise_separation
    {width cap digest outLen : ℕ → ℕ} {hash outer : List Bool → List Bool → List Bool}
    (hPF : PrefixFreePseudorandomFunctionOn
      (PRF.nonemptyBlockWordValid width (fun n => cap n + 1)) digest hash)
    (hOuter : PseudorandomFunctionOver digest outLen outer)
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hCap : ComputableInPolyTime cap encUnary encUnary)
    (hExtend : PRF.IsBlockExtendableOn width (PRF.boundedBlockWordValid width cap) hash)
    (hEmpty : ∀ key, (hash key []).length = digest key.length)
    (hDigestSpace : Negligible (fun n => ((2 : ℝ≥0) ^ digest n)⁻¹)) :
    let width' := replaceAt badLevel 1 width
    let cap' := replaceAt badLevel 2 cap
    let digest' := replaceAt badLevel 10 digest
    let outLen' := replaceAt badLevel 10 outLen
    let valid' := PRF.boundedBlockWordValid width' cap'
    let extended' := PRF.nonemptyBlockWordValid width' (fun n => cap' n + 1)
    let hash' := replaceFamilyAt badLevel (repairedHash 10 fallbackTen) hash
    let outer' := replaceFamilyAt badLevel (outerWord 10) outer
    let test := compositeCollisionTest 10
    Game.Indistinguishable
        (fun A n => ProbComp.eval
          (PRF.hashThenPRFWordRealGame id valid' (fun _ => hash') outer' A n))
        (fun A n => (ProbComp.eval (PRF.hashThenPRFWordIdealRun outLen' valid' A (n, []))).map
          Prod.fst) (IsOraclePPT encBool) ∧
      IsOraclePPT encBool test ∧ (test badLevel []).IsQueryBounded 3 ∧
      ∀ outerTest innerTest, IsPrefixFreeOraclePPT extended' digest' innerTest →
        EncryptedPointwiseComparison badLevel digest' outLen' valid' extended' hash' outer'
          outerTest innerTest test := by
  intro width' cap' digest' outLen' valid' extended' hash' outer' test
  obtain ⟨hPF', hOuter', hWidth', hCap', hExtend', hEmpty', hDigestSpace'⟩ :=
    patchedEncryptedPrfPremises hPF hOuter hWidth hCap hExtend hEmpty hDigestSpace
  exact ⟨hPF'.encrypted_indistinguishable hEmpty' hOuter' hWidth' hCap' hExtend' hDigestSpace',
    compositeCollisionTest_isOraclePPT 10, compositeCollisionTest_queryBound 10 badLevel,
    fun outerTest innerTest hi =>
      patchedEncryptedPrf_separation width cap digest outLen hash outer outerTest innerTest
        (hi.2 badLevel)⟩
