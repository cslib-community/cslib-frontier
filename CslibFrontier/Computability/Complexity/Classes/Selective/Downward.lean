/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Selective
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction.TuringAutoreducible
import CslibFrontier.Computability.Complexity.Classes.Selective.Chain
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Downward self-reducibility, `PSPACE`, and `P`-selective sets

A set `A` is *downward self-reducible* (`Cslib.Complexity.DownwardSelfReducible`) when a
polynomial-time deterministic oracle program decides `A` relative to `enc '' A` while every oracle
query made on input `a` encodes an instance `b` of strictly smaller encoded length
`(enc b).length < (enc a).length` [Balcazar1990], [HemaspaandraTorenvliet2003].

This module establishes the two central structural theorems relating downward self-reducibility to
`PSPACE` and `P`-selectivity, together with concrete witnesses and disjunctive/conjunctive
specializations:

1. **Downward self-reducible sets lie in `PSPACE`**
   (`Cslib.Complexity.DownwardSelfReducible.mem_PSPACE`): an explicit-stack depth-first evaluator
   simulates the clocked oracle machine recursively whenever a query has strictly shorter length.
   Recursion depth is at most `(enc a).length + 1`, so the stack occupies polynomial space and
   terminates within `2 ^ ((clock L + 2) * (L + 1))` stack transitions.
2. **Self-reducible `P`-selective sets lie in `P`**:
   * Disjunctively and conjunctively downward self-reducible `P`-selective sets lie in `P` for
     every encoding `enc` (`Cslib.Complexity.DisjunctiveDownwardSelfReducible.mem_P_of_mem_PSel`,
     `Cslib.Complexity.ConjunctiveDownwardSelfReducible.mem_P_of_mem_PSel`), by iteratively
     replacing the current instance with the selector winner or loser of its shorter queries.
   * General (adaptive Turing) downward self-reducible `P`-selective sets lie in `P`
     (`Cslib.Complexity.DownwardSelfReducible.mem_P_of_mem_PSel` on `encBits`, and
     `Cslib.Complexity.DownwardSelfReducible.mem_P_of_mem_PSel_of_range_mem_P` for every encoding
     whose range lies in `P`), via Buhrman–Torenvliet's two-oracle compression (`C(x)` and `B(x)`),
     which in one polynomial-time step either decides `x ∈ A` directly or produces a strictly
     shorter query `q` equivalent to `x` (`x ∈ A ↔ q ∈ A`).
   * On `encBits`, this yields the exact characterization
     `A ∈ P encBits ↔ DownwardSelfReducible encBits A ∧ A ∈ PSel encBits`
     (`Cslib.Complexity.mem_P_iff_downwardSelfReducible_and_mem_PSel`).
3. **`SAT` is disjunctively downward self-reducible**
   (`Cslib.Complexity.SAT.disjunctiveDownwardSelfReducible`,
   `Cslib.Complexity.SAT.downwardSelfReducible`), via literal substitution
   `Cslib.Complexity.SAT.substCNF`, which deletes satisfied clauses and false literal occurrences
   and therefore strictly shrinks `encCNF`.

## Main definitions

* `Cslib.Complexity.DownwardSelfReducible`: adaptive polynomial-time downward self-reducibility.
* `Cslib.Complexity.DisjunctiveDownwardSelfReducible`,
  `Cslib.Complexity.ConjunctiveDownwardSelfReducible`: disjunctive and conjunctive downward
  self-reducibility.
* `Cslib.Complexity.SAT.substCNF`: literal substitution on CNF formulas.

## Main results

* `Cslib.Complexity.DownwardSelfReducible.mem_PSPACE`: every downward self-reducible set lies in
  `PSPACE`.
* `Cslib.Complexity.DisjunctiveDownwardSelfReducible.mem_P_of_mem_PSel`,
  `Cslib.Complexity.ConjunctiveDownwardSelfReducible.mem_P_of_mem_PSel`: disjunctive and
  conjunctive downward self-reducible `P`-selective sets lie in `P` for every encoding.
* `Cslib.Complexity.DownwardSelfReducible.mem_P_of_mem_PSel`,
  `Cslib.Complexity.DownwardSelfReducible.mem_P_of_mem_PSel_of_range_mem_P`: general downward
  self-reducible `P`-selective sets lie in `P`.
* `Cslib.Complexity.mem_P_iff_downwardSelfReducible_and_mem_PSel`: `P = DSR ∩ PSel` on bitstrings.
* `Cslib.Complexity.SAT.disjunctiveDownwardSelfReducible`,
  `Cslib.Complexity.SAT.downwardSelfReducible`: `SAT` is (disjunctively) downward self-reducible.

## References

* [J. L. Balcázar, *Self-Reducibility*][Balcazar1990]
* [H. Buhrman and L. Torenvliet, *P-Selective Self-Reducible Sets: A New Characterization of
  P*][BuhrmanTorenvliet1996]
* [L. A. Hemaspaandra and L. Torenvliet, *Theory of Semi-Feasible
  Algorithms*][HemaspaandraTorenvliet2003]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.Probability _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Definitions and basic closure properties -/

/-- `A` is *downward self-reducible* with respect to `enc`: a deterministic polynomial-time oracle
program decides `A` relative to `enc '' A` while every oracle request made on input `a` encodes
an instance `b` of strictly shorter encoded length `(enc b).length < (enc a).length`. -/
@[expose] def DownwardSelfReducible {α : Type} (enc : α ↪ List Bool) (A : Set α) : Prop :=
  ∃ program : α → WordQueryComp Unit Bool,
    IsOraclePolyTimeOn enc encBool program ∧
    (∀ a, ∀ q ∈ OracleComp.queriesWith (languageOracle (enc '' A)) (program a),
      ∃ b : α, q.2 = enc b ∧ (enc b).length < (enc a).length) ∧
    ∀ a, a ∈ A ↔
      OracleComp.interpret (m := Id) (languageOracle (enc '' A)) (program a) = true

/-- `A` is *disjunctively downward self-reducible* with respect to `enc`: on each input `a`, if
`r a = 0` then a polynomial-time base predicate `base a` decides `a ∈ A`; otherwise `a ∈ A` holds
iff at least one of the `r a` polynomial-time queries `q (a, i)` of strictly shorter encoding lies
in `A`. -/
@[expose] def DisjunctiveDownwardSelfReducible {α : Type} (enc : α ↪ List Bool)
    (A : Set α) : Prop :=
  ∃ (r : α → ℕ) (q : α × ℕ → α) (base : α → Bool),
    (ComputableInPolyTime r enc encUnary ∧
      ComputableInPolyTime q (encProd enc encUnary) enc ∧
      ComputableInPolyTime base enc encBool) ∧
    (∀ a i, i < r a → (enc (q (a, i))).length < (enc a).length) ∧
    ∀ a, a ∈ A ↔ if r a = 0 then base a = true else ∃ i < r a, q (a, i) ∈ A

/-- `A` is *conjunctively downward self-reducible* with respect to `enc`: on each input `a`, if
`r a = 0` then a polynomial-time base predicate `base a` decides `a ∈ A`; otherwise `a ∈ A` holds
iff every one of the `r a` polynomial-time queries `q (a, i)` of strictly shorter encoding lies in
`A`. -/
@[expose] def ConjunctiveDownwardSelfReducible {α : Type} (enc : α ↪ List Bool)
    (A : Set α) : Prop :=
  ∃ (r : α → ℕ) (q : α × ℕ → α) (base : α → Bool),
    (ComputableInPolyTime r enc encUnary ∧
      ComputableInPolyTime q (encProd enc encUnary) enc ∧
      ComputableInPolyTime base enc encBool) ∧
    (∀ a i, i < r a → (enc (q (a, i))).length < (enc a).length) ∧
    ∀ a, a ∈ A ↔ if r a = 0 then base a = true else ∀ i < r a, q (a, i) ∈ A

/-- On bitstring languages with `encBits`, downward self-reducibility simply requires every oracle
request to be strictly shorter than the input word. -/
theorem downwardSelfReducible_bits_iff {A : Set (List Bool)} :
    DownwardSelfReducible encBits A ↔
      ∃ program : List Bool → WordQueryComp Unit Bool,
        IsOraclePolyTimeOn encBits encBool program ∧
        (∀ x, ∀ q ∈ OracleComp.queriesWith (languageOracle A) (program x),
          q.2.length < x.length) ∧
        ∀ x, x ∈ A ↔ OracleComp.interpret (m := Id) (languageOracle A) (program x) = true := by
  have himg : encBits '' A = A := Set.image_id A
  simp only [DownwardSelfReducible, himg, encBits_apply]
  refine exists_congr fun program => and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro h x q hq
    obtain ⟨b, hb, hlt⟩ := h x q hq
    exact hb ▸ hlt
  · intro h x q hq
    exact ⟨q.2, rfl, h x q hq⟩

/-- Every language in `P` is downward self-reducible (making zero oracle queries). -/
theorem DownwardSelfReducible.of_mem_P {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ P enc) : DownwardSelfReducible enc A := by
  obtain ⟨f, hf, hdec⟩ := hA
  refine ⟨fun a => pure (f a), (hf.isOraclePPTOn (Operation := Unit)).isOraclePolyTimeOn,
    fun _ _ hq => by simp only [OracleComp.queriesWith_pure, List.not_mem_nil] at hq,
    fun a => by
      change a ∈ A ↔ f a = true
      exact hdec a⟩

/-- Every downward self-reducible set is polynomial-time Turing autoreducible: strictly shorter
queries can never equal the input. -/
theorem DownwardSelfReducible.polyTimeTuringAutoreducible {α : Type} {enc : α ↪ List Bool}
    {A : Set α} (h : DownwardSelfReducible enc A) : PolyTimeTuringAutoreducible enc A := by
  obtain ⟨program, hcert, hshort, hdec⟩ := h
  refine ⟨program, hcert.isOraclePPTOn, fun a q hq heq => ?_, hdec⟩
  obtain ⟨b, hb, hlt⟩ := hshort a q hq
  rw [heq] at hb
  rw [← hb] at hlt
  exact Nat.lt_irrefl _ hlt

/-- De Morgan duality between disjunctive and conjunctive downward self-reducibility. -/
theorem disjunctiveDownwardSelfReducible_iff_conjunctive_compl {α : Type} {enc : α ↪ List Bool}
    {A : Set α} :
    DisjunctiveDownwardSelfReducible enc A ↔ ConjunctiveDownwardSelfReducible enc Aᶜ := by
  constructor <;> rintro ⟨r, q, base, ⟨hr, hq, hbase⟩, hlen, hA⟩
  · refine ⟨r, q, fun a => !base a, ⟨hr, hq, by polytime⟩, hlen, fun a => ?_⟩
    rw [Set.mem_compl_iff, hA a]
    split_ifs <;> simp
  · refine ⟨r, q, fun a => !base a, ⟨hr, hq, by polytime⟩, hlen, fun a => ?_⟩
    have ha := hA a
    rw [Set.mem_compl_iff] at ha
    split_ifs at ha ⊢
    · simp only [Bool.not_eq_true', Bool.eq_false_iff]
      exact not_iff_not.mp (by simpa using ha)
    · simpa [not_forall] using not_congr ha

private theorem mem_queriesWith_queryWords_local
    (answer : Unit × List Bool → List Bool) (words : List (List Bool))
    {q : Unit × List Bool} (hq : q ∈ OracleComp.queriesWith answer (queryWords words)) :
    q.2 ∈ words :=
  let rec go : ∀ (ws : List (List Bool)) (acc : List Bool),
      q ∈ OracleComp.queriesWith answer (OracleComp.iterate ws.length queryWordsStep (ws, acc)) →
        q.2 ∈ ws
    | [], _, h => by simp at h
    | w :: rest, acc, h => by
      rw [List.length_cons, OracleComp.iterate_succ_bind, OracleComp.queriesWith_bind] at h
      rcases List.mem_append.mp h with h₁ | h₂
      · simp only [queryWordsStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons, OracleComp.queriesWith_map, OracleComp.queriesWith_query,
          List.mem_singleton] at h₁
        simp [h₁]
      · exact List.mem_cons_of_mem w (go rest _ h₂)
  go words [] (by simpa [queryWords, OracleComp.queriesWith_map] using hq)

private theorem downwardSelfReducible_of_nonadaptive {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {r : α → ℕ} {q : α × ℕ → α} {base : α → Bool} {comb : List Bool → Bool}
    (hr : ComputableInPolyTime r enc encUnary)
    (hq : ComputableInPolyTime q (encProd enc encUnary) enc)
    (hbase : ComputableInPolyTime base enc encBool)
    (hcomb : ComputableInPolyTime comb encBits encBool)
    (hlen : ∀ a i, i < r a → (enc (q (a, i))).length < (enc a).length)
    (hA : ∀ a, a ∈ A ↔
      if r a = 0 then base a = true
      else comb ((List.range (r a)).map fun i =>
        @decide (enc (q (a, i)) ∈ enc '' A) (Classical.propDecidable _)) = true) :
    DownwardSelfReducible enc A := by
  classical
  let words : α → List (List Bool) := fun a => (List.range (r a)).map fun i => enc (q (a, i))
  let prog : α → WordQueryComp Unit Bool := fun a =>
    if r a = 0 then pure (base a) else comb <$> queryWords (words a)
  refine ⟨prog, ?_, fun a qr hqr => ?_, fun a => ?_⟩
  · have _ := hq.encoding_comp
    have _ := isOraclePPTOn_queryWords
    refine IsOraclePPTOn.isOraclePolyTimeOn ?_
    have hstep : IsOraclePPTOn enc encBool (fun a =>
        if r a = 0 then pure (base a)
        else comb <$> OracleComp.interpret ProbOracleComp.query (queryWords (words a))) := by
      realize_ppt [words]
    refine hstep.congr fun a State oracle s => ?_
    unfold prog
    split_ifs <;> simp only [OracleComp.interpret_pure, OracleComp.interpret_map]
  · unfold prog at hqr
    split_ifs at hqr with hr0
    · simp only [OracleComp.queriesWith_pure, List.not_mem_nil] at hqr
    · rw [OracleComp.queriesWith_map] at hqr
      obtain ⟨i, hi, hqi⟩ := by
        simpa only [words, List.mem_map, List.mem_range] using
          mem_queriesWith_queryWords_local (languageOracle (enc '' A)) (words a) hqr
      exact ⟨q (a, i), hqi.symm, hlen a i hi⟩
  · rw [hA a]
    unfold prog
    split_ifs with hr0
    · rfl
    · rw [OracleComp.interpret_map]
      change _ ↔ comb (OracleComp.interpret (m := Id) (languageOracle (enc '' A))
        (queryWords (words a))) = true
      rw [interpret_queryWords]
      simp [words, List.map_map, Function.comp_def]

/-- Every disjunctively downward self-reducible set is downward self-reducible. -/
theorem DisjunctiveDownwardSelfReducible.downwardSelfReducible {α : Type} {enc : α ↪ List Bool}
    {A : Set α} (h : DisjunctiveDownwardSelfReducible enc A) : DownwardSelfReducible enc A := by
  classical
  obtain ⟨r, q, base, ⟨hr, hq, hbase⟩, hlen, hA⟩ := h
  refine downwardSelfReducible_of_nonadaptive hr hq hbase
    (by polytime : ComputableInPolyTime (fun ans : List Bool => ans.any id) encBits encBool)
    hlen fun a => (hA a).trans ?_
  split_ifs
  · rfl
  · simp [enc.injective.mem_set_image]

/-- Every conjunctively downward self-reducible set is downward self-reducible. -/
theorem ConjunctiveDownwardSelfReducible.downwardSelfReducible {α : Type} {enc : α ↪ List Bool}
    {A : Set α} (h : ConjunctiveDownwardSelfReducible enc A) : DownwardSelfReducible enc A := by
  classical
  obtain ⟨r, q, base, ⟨hr, hq, hbase⟩, hlen, hA⟩ := h
  refine downwardSelfReducible_of_nonadaptive hr hq hbase
    (by polytime : ComputableInPolyTime (fun ans : List Bool => ans.all id) encBits encBool)
    hlen fun a => (hA a).trans ?_
  split_ifs
  · rfl
  · simp [enc.injective.mem_set_image]

/-! ### Shared oracle-machine trace helpers -/

/-- Extract a fixed-coin `MultiTapePTM` whose `OracleComp` run tree agrees literally with
`encBool <$> program a` for every `a`. -/
private theorem exists_ptm_tree_eq {α : Type} {enc : α ↪ List Bool}
    {program : α → WordQueryComp Unit Bool} (hcert : IsOraclePolyTimeOn enc encBool program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ),
      ∀ a, machine.run (pure false) (fun op word => OracleComp.query (op, word))
          (c * ((enc a).length + 1) ^ d) (enc a) = encBool <$> program a := by
  obtain ⟨k, Control, hfin, machine, c, d, hrun⟩ :=
    hcert.isOraclePPTOn.exists_run_pure_false_stateM
  refine ⟨k, Control, hfin, machine, c, d, fun a => ?_⟩
  refine OracleComp.eq_of_interpret_stateM_eq fun σ step s => ?_
  rw [OracleComp.interpret_map, StateT.run_map]
  exact hrun a σ step s

/-- Any pending oracle query encountered before the clock expires appears in `queriesWith`. -/
private theorem pendingRequest_mem_queriesWith_runConfigFrom {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (ans : Unit × List Bool → List Bool) :
    ∀ {t i : ℕ} (_hi : i < t)
      (finCfg : MultiTapeMachine.FiniteConfig k Bool Control Unit)
      (cfg : MultiTapeMachine.Config k Bool Control Unit finCfg.tapes.input),
      finCfg.Represents cfg →
      (machine.pendingQuery ((machine.answerStep ans)^[i] finCfg)).isSome = true →
      ((), machine.pendingRequest ((machine.answerStep ans)^[i] finCfg)) ∈
        OracleComp.queriesWith ans (machine.runConfigFrom (pure false)
          (fun op word => OracleComp.query (op, word)) t cfg)
  | 0, _, hi, _, _, _, _ => (Nat.not_lt_zero _ hi).elim
  | t + 1, i, hi, finCfg, cfg, hrep, hpend => by
    cases hfs : finCfg.tapes.state with
    | none =>
      have hfix : (machine.answerStep ans)^[i] finCfg = finCfg :=
        Function.iterate_fixed (by simp only [MultiTapePTM.answerStep, hfs]) i
      rw [hfix] at hpend
      simp [MultiTapePTM.pendingQuery, hfs] at hpend
    | some q =>
      simp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom,
        hrep.tapes.state.symm.trans hfs, map_pure, pure_bind, ← hrep.tapes.inputSymbol,
        ← hrep.tapes.workTapeSymbols, ← hrep.answerSymbols]
      cases htr : machine.tr q finCfg.tapes.inputSymbol finCfg.tapes.workTapeSymbols
          finCfg.answerSymbols false with
      | step action symbol move =>
        cases i with
        | zero => simp [MultiTapePTM.pendingQuery, hfs, htr] at hpend
        | succ i =>
          rw [Function.iterate_succ_apply] at hpend ⊢
          simp only [MultiTapePTM.answerStep, hfs, htr] at hpend ⊢
          exact pendingRequest_mem_queriesWith_runConfigFrom machine ans (Nat.lt_of_succ_lt_succ hi)
            _ _ (hrep.step ..) hpend
      | query op next =>
        rw [OracleComp.queriesWith_bind, OracleComp.queriesWith_query, OracleComp.interpret_query,
          List.mem_append, List.mem_singleton]
        cases i with
        | zero =>
          left
          have hop : op = () := Subsingleton.elim _ _
          subst hop
          simp [MultiTapePTM.pendingRequest, MultiTapePTM.pendingQuery, hfs, htr, hrep.queries]
        | succ i =>
          right
          rw [Function.iterate_succ_apply] at hpend ⊢
          simp only [MultiTapePTM.answerStep, hfs, htr] at hpend ⊢
          rw [← hrep.queries op]
          exact pendingRequest_mem_queriesWith_runConfigFrom machine ans (Nat.lt_of_succ_lt_succ hi)
            _ _ (hrep.receive ..) hpend

private theorem pendingRequest_mem_queriesWith_run {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (ans : Unit × List Bool → List Bool)
    (w : List Bool) {fuel i : ℕ} (hi : i < fuel)
    (hpend : (machine.pendingQuery ((machine.answerStep ans)^[i]
      (MultiTapeMachine.FiniteConfig.init machine.initial w))).isSome = true) :
    ((), machine.pendingRequest ((machine.answerStep ans)^[i]
      (MultiTapeMachine.FiniteConfig.init machine.initial w))) ∈
      OracleComp.queriesWith ans (machine.run (pure false)
        (fun op word => OracleComp.query (op, word)) fuel w) := by
  simp only [MultiTapePTM.run, MultiTapePTM.runFrom, OracleComp.queriesWith_map]
  exact pendingRequest_mem_queriesWith_runConfigFrom machine ans hi _ _
    (MultiTapeMachine.FiniteConfig.represents_init _ _) hpend

private theorem input_iterate_answerStep_eq {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (ans : Unit × List Bool → List Bool)
    (x : List Bool) (m : ℕ) :
    (((machine.answerStep ans)^[m]
      (MultiTapeMachine.FiniteConfig.init machine.initial x)).tapes.input) = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', MultiTapePTM.answerStep]
    split <;> first | exact ih | (split <;> exact ih)

private theorem answerStep_languageOracle_eq {k : ℕ} {Control : Type} (A : Set (List Bool))
    (machine : MultiTapePTM k Bool Control Unit)
    (cfg : MultiTapeMachine.FiniteConfig k Bool Control Unit) :
    machine.answerStep (languageOracle A) cfg =
      if (machine.pendingQuery cfg).isSome then
        machine.receiveBit
          (cfg, @decide (machine.pendingRequest cfg ∈ A) (Classical.propDecidable _))
      else machine.localStep cfg := by
  classical
  have hbit := machine.answerStep_bit (fun u => decide (u ∈ A)) cfg
  have hans : (fun q : Unit × List Bool => [decide (q.2 ∈ A)]) = languageOracle A :=
    funext fun q => (languageOracle_apply A q).symm
  simpa [hans] using hbit

private theorem decide_answerStep_output {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    {program : α → WordQueryComp Unit Bool}
    (htree : ∀ a, machine.run (pure false) (fun op word => OracleComp.query (op, word))
      (c * ((enc a).length + 1) ^ d) (enc a) = encBool <$> program a)
    (hdec : ∀ a, a ∈ A ↔
      OracleComp.interpret (m := Id) (languageOracle (enc '' A)) (program a) = true)
    (a : α) :
    decide (((machine.answerStep (languageOracle (enc '' A)))^[c * ((enc a).length + 1) ^ d]
      (MultiTapeMachine.FiniteConfig.init machine.initial (enc a))).tapes.output = [true]) =
      @decide (a ∈ A) (Classical.propDecidable _) := by
  classical
  have hrun := machine.interpret_run_pure_false (languageOracle (enc '' A))
    (c * ((enc a).length + 1) ^ d) (enc a)
  rw [← hrun, htree a, OracleComp.interpret_map]
  change decide (encBool (OracleComp.interpret (m := Id) (languageOracle (enc '' A))
    (program a)) = [true]) = decide (a ∈ A)
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hdec a]
  cases OracleComp.interpret (m := Id) (languageOracle (enc '' A)) (program a) <;>
    simp [encBool_apply]

/-! ### Part 1: Downward self-reducible sets lie in `PSPACE` -/

/-- One transition of the explicit-stack depth-first evaluator for a downward self-reduction:
a frame `(cfg, rem)` with `rem = 0` pops and feeds its 1-bit output to its parent (or stores the
final answer if top-level); a frame with `rem > 0` and a strictly shorter pending query pushes a
child frame; otherwise it advances locally by one step. -/
private def dsrEvalStep {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    (s : List (MultiTapeMachine.FiniteConfig k Bool Control Unit × ℕ) × Bool) :
    List (MultiTapeMachine.FiniteConfig k Bool Control Unit × ℕ) × Bool :=
  let defFrame : MultiTapeMachine.FiniteConfig k Bool Control Unit × ℕ :=
    (MultiTapeMachine.FiniteConfig.init machine.initial [], 0)
  if s.1.isEmpty then s
  else
    let top := s.1.headD defFrame
    let rest := s.1.tail
    if top.2 = 0 then
      let outBit := decide (top.1.tapes.output = [true])
      if rest.isEmpty then ([], outBit)
      else
        let par := rest.headD defFrame
        ((machine.receiveBit (par.1, outBit), par.2 - 1) :: rest.tail, s.2)
    else if (machine.pendingQuery top.1).isSome then
      let req := machine.pendingRequest top.1
      if req.length < top.1.tapes.input.length then
        ((MultiTapeMachine.FiniteConfig.init machine.initial req,
          c * (req.length + 1) ^ d) :: top :: rest, s.2)
      else
        ((machine.receiveBit (top.1, false), top.2 - 1) :: rest, s.2)
    else
      ((machine.localStep top.1, top.2 - 1) :: rest, s.2)

private theorem dsrEvalStep_nil {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ) (b : Bool) :
    dsrEvalStep machine c d ([], b) = ([], b) := rfl

private theorem pendingQuery_isSome_pt {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) :
    ComputableInPolyTime (fun cfg => (machine.pendingQuery cfg).isSome)
      encFiniteConfig encBool :=
  (ComputableInPolyTime.of_finite Option.isSome).comp machine.pendingQuery_pt

private theorem computableInPolyTime_dsrEvalStep {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ) :
    ComputableInPolyTime (dsrEvalStep machine c d)
      (encProd (encList (encProd encFiniteConfig encUnary)) encBool)
      (encProd (encList (encProd encFiniteConfig encUnary)) encBool) := by
  let encFrame := encProd (encFiniteConfig (k := k) (State := Control) (Oracle := Unit)) encUnary
  let encSt := encProd (encList encFrame) encBool
  have _ := pendingQuery_isSome_pt machine
  have hreq := machine.pendingRequest_pt
  have _ := machine.receiveBit_pt
  have _ := machine.localStep_pt
  have hinit : ComputableInPolyTime
      (fun w : List Bool => MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Unit)
        machine.initial w) encBits encFiniteConfig :=
    ComputableInPolyTime.finiteConfig_init ComputableInPolyTime.id' machine.initial
  let defFrame : MultiTapeMachine.FiniteConfig k Bool Control Unit × ℕ :=
    (MultiTapeMachine.FiniteConfig.init machine.initial [], 0)
  have htop : ComputableInPolyTime (fun s : _ × Bool => s.1.headD defFrame) encSt encFrame :=
    ComputableInPolyTime.listHeadDWithInput (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.const defFrame)
  have hrest : ComputableInPolyTime (fun s : _ × Bool => s.1.tail) encSt (encList encFrame) :=
    (ComputableInPolyTime.listTail encFrame).comp (ComputableInPolyTime.fst _ _)
  have hpar : ComputableInPolyTime (fun s : _ × Bool => s.1.tail.headD defFrame) encSt encFrame :=
    ComputableInPolyTime.listHeadDWithInput hrest (ComputableInPolyTime.const defFrame)
  have _ := (ComputableInPolyTime.listTail encFrame).comp hrest
  have hcfg := (ComputableInPolyTime.fst _ _).comp htop
  have _ := (ComputableInPolyTime.snd _ _).comp htop
  have _ := (ComputableInPolyTime.fst _ _).comp hpar
  have _ := (ComputableInPolyTime.snd _ _).comp hpar
  have _ : ComputableInPolyTime
      (fun s : _ × Bool => decide ((s.1.headD defFrame).1.tapes.output = [true]))
      encSt encBool := by polytime
  have _ : ComputableInPolyTime
      (fun s : _ × Bool => (MultiTapeMachine.FiniteConfig.init machine.initial
        (machine.pendingRequest (s.1.headD defFrame).1),
        c * ((machine.pendingRequest (s.1.headD defFrame).1).length + 1) ^ d))
      encSt encFrame :=
    (hinit.comp (hreq.comp hcfg)).prod (by polytime)
  unfold dsrEvalStep
  polytime

/-- Every frame in a stack of height `≤ H` whose configurations obey `SpaceBound L (clock L) 1`
and `rem ≤ clock L` fits inside a polynomial-length encoding. -/
private theorem dsrEvalState_enc_le {k : ℕ} {Control : Type} [Finite Control]
    {cf : ℕ}
    (hcf : ∀ inputSize steps answerSize
      (cfg : MultiTapeMachine.FiniteConfig k Bool Control Unit),
      cfg.SpaceBound inputSize steps answerSize →
      (encFiniteConfig cfg).length ≤ cf * (inputSize + steps + answerSize + 1))
    {L C H : ℕ} {s : List (MultiTapeMachine.FiniteConfig k Bool Control Unit × ℕ) × Bool}
    (hlen : s.1.length ≤ H)
    (hframes : ∀ f ∈ s.1, f.1.SpaceBound L C 1 ∧ f.2 ≤ C) :
    (encProd (encList (encProd encFiniteConfig encUnary)) encBool s).length ≤
      2 * (H * (2 * (2 * (cf * (L + C + 1 + 1)) + 1 + C) + 1)) + 2 := by
  have hframe_le : ∀ f ∈ s.1,
      (encProd encFiniteConfig encUnary f).length ≤ 2 * (cf * (L + C + 1 + 1)) + 1 + C := by
    intro f hf
    obtain ⟨hsb, hrem⟩ := hframes f hf
    have h1 := hcf L C 1 f.1 hsb
    enc_len [length_encProd, encUnary_apply]
  have hlist_le : (encList (encProd encFiniteConfig encUnary) s.1).length ≤
      H * (2 * (2 * (cf * (L + C + 1 + 1)) + 1 + C) + 1) :=
    (length_encList_le (encProd encFiniteConfig encUnary) s.1 hframe_le).trans
      (Nat.mul_le_mul_right _ hlen)
  enc_len [length_encProd, encBool_apply]

/-- Helper for a single local (non-query) step inside `dsrEvalStep_correct`. -/
private theorem dsrEvalStep_local_advance {k : ℕ} {Control : Type} {A : Set (List Bool)}
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    {w : List Bool} {n i : ℕ} (hi : i < c * (n + 1) ^ d)
    (hpend : (machine.pendingQuery ((machine.answerStep (languageOracle A))^[i]
      (MultiTapeMachine.FiniteConfig.init machine.initial w))).isSome ≠ true)
    (rest : List (MultiTapeMachine.FiniteConfig k Bool Control Unit × ℕ)) (res : Bool) :
    dsrEvalStep machine c d
      (((machine.answerStep (languageOracle A))^[i]
          (MultiTapeMachine.FiniteConfig.init machine.initial w),
        c * (n + 1) ^ d - i) :: rest, res) =
      (((machine.answerStep (languageOracle A))^[i + 1]
          (MultiTapeMachine.FiniteConfig.init machine.initial w),
        c * (n + 1) ^ d - (i + 1)) :: rest, res) := by
  have hrem_pos : c * (n + 1) ^ d - i ≠ 0 := by omega
  have hstep : machine.localStep ((machine.answerStep (languageOracle A))^[i]
      (MultiTapeMachine.FiniteConfig.init machine.initial w)) =
      (machine.answerStep (languageOracle A))^[i + 1]
        (MultiTapeMachine.FiniteConfig.init machine.initial w) := by
    rw [Function.iterate_succ_apply', answerStep_languageOracle_eq, ite_eq_right hpend]
  simp only [dsrEvalStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
    List.tail_cons, ite_eq_right hrem_pos, ite_eq_right hpend, hstep]
  rw [show c * (n + 1) ^ d - i - 1 = c * (n + 1) ^ d - (i + 1) by omega]

open Classical in
/-- Helper for a single recursive-query step inside `dsrEvalStep_correct`. -/
private theorem dsrEvalStep_query_advance {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    {program : α → WordQueryComp Unit Bool}
    (htree : ∀ a, machine.run (pure false) (fun op word => OracleComp.query (op, word))
      (c * ((enc a).length + 1) ^ d) (enc a) = encBool <$> program a)
    (hdec : ∀ a, a ∈ A ↔
      OracleComp.interpret (m := Id) (languageOracle (enc '' A)) (program a) = true)
    {a b : α} {n i : ℕ} (hi : i < c * (n + 1) ^ d)
    (hpend : (machine.pendingQuery ((machine.answerStep (languageOracle (enc '' A)))^[i]
      (MultiTapeMachine.FiniteConfig.init machine.initial (enc a)))).isSome = true)
    (hb_eq : machine.pendingRequest ((machine.answerStep (languageOracle (enc '' A)))^[i]
      (MultiTapeMachine.FiniteConfig.init machine.initial (enc a))) = enc b)
    (hb_lt : (enc b).length < (enc a).length)
    (rest : List (MultiTapeMachine.FiniteConfig k Bool Control Unit × ℕ)) (res : Bool) :
    let ans : Unit × List Bool → List Bool := languageOracle (enc '' A)
    let parent := ((machine.answerStep ans)^[i]
      (MultiTapeMachine.FiniteConfig.init machine.initial (enc a)), c * (n + 1) ^ d - i)
    let childInit := (MultiTapeMachine.FiniteConfig.init machine.initial (enc b),
      c * ((enc b).length + 1) ^ d)
    let childFinal := ((machine.answerStep ans)^[c * ((enc b).length + 1) ^ d]
      (MultiTapeMachine.FiniteConfig.init machine.initial (enc b)), 0)
    dsrEvalStep machine c d (parent :: rest, res) = (childInit :: parent :: rest, res) ∧
    dsrEvalStep machine c d (childFinal :: parent :: rest, res) =
      (((machine.answerStep ans)^[i + 1]
          (MultiTapeMachine.FiniteConfig.init machine.initial (enc a)),
        c * (n + 1) ^ d - (i + 1)) :: rest, res) := by
  dsimp only
  have hrem_pos : c * (n + 1) ^ d - i ≠ 0 := by omega
  have hinp := input_iterate_answerStep_eq machine (languageOracle (enc '' A)) (enc a) i
  refine ⟨by simp only [dsrEvalStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    List.headD_cons, List.tail_cons, ite_eq_right hrem_pos, hpend, hb_eq, hinp, hb_lt], ?_⟩
  have hout_b : decide (((machine.answerStep (languageOracle (enc '' A)))^[c *
        ((enc b).length + 1) ^ d]
        (MultiTapeMachine.FiniteConfig.init machine.initial (enc b))).tapes.output = [true]) =
      decide (enc b ∈ enc '' A) := by
    rw [decide_answerStep_output machine c d htree hdec b, Bool.eq_iff_iff, decide_eq_true_eq,
      decide_eq_true_eq, enc.injective.mem_set_image]
  have hrec : machine.receiveBit ((machine.answerStep (languageOracle (enc '' A)))^[i]
      (MultiTapeMachine.FiniteConfig.init machine.initial (enc a)),
      decide (((machine.answerStep (languageOracle (enc '' A)))^[c *
        ((enc b).length + 1) ^ d]
        (MultiTapeMachine.FiniteConfig.init machine.initial (enc b))).tapes.output = [true])) =
      (machine.answerStep (languageOracle (enc '' A)))^[i + 1]
        (MultiTapeMachine.FiniteConfig.init machine.initial (enc a)) := by
    rw [hout_b, Function.iterate_succ_apply', answerStep_languageOracle_eq, ite_eq_left hpend,
      hb_eq]
  simp only [dsrEvalStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
    List.tail_cons]
  exact congrArg (fun p => (p :: rest, res)) (Prod.ext hrec (by omega))

private theorem dsrEvalStep_spaceBound_cfg {k : ℕ} {Control : Type} {A : Set (List Bool)}
    (machine : MultiTapePTM k Bool Control Unit) {w : List Bool} {n C i : ℕ}
    (hw : w.length = n) (hi : i ≤ C) :
    ((machine.answerStep (languageOracle A))^[i]
      (MultiTapeMachine.FiniteConfig.init machine.initial w)).SpaceBound n C 1 := by
  classical
  have h := machine.spaceBound_iterate_answerStep (fun u => decide (u ∈ A)) w i
  have hans : (fun q : Unit × List Bool => [decide (q.2 ∈ A)]) = languageOracle A :=
    funext fun q => (languageOracle_apply A q).symm
  rw [hans] at h
  exact h.mono (by rw [hw]) hi le_rfl

private theorem dsrEvalStep_time_bound {n clockN M : ℕ} (hM : clockN + 2 ≤ M)
    {t : ℕ} (ht : t ≤ clockN * (if n = 0 then 1 else M ^ n + 1)) :
    t + 1 ≤ M ^ (n + 1) := by
  cases n with
  | zero => simp only [ite_true, mul_one, Nat.zero_add, pow_one] at ht ⊢; omega
  | succ m =>
    simp only [Nat.succ_ne_zero, ite_false] at ht
    have hMn : M ≤ M ^ (m + 1) :=
      (pow_one M).symm.trans_le (Nat.pow_le_pow_right (by omega) (Nat.succ_pos m))
    calc t + 1 ≤ clockN * M ^ (m + 1) + (clockN + 1) := by linarith
      _ ≤ clockN * M ^ (m + 1) + M ^ (m + 1) := by omega
      _ = (clockN + 1) * M ^ (m + 1) := by ring
      _ ≤ M * M ^ (m + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = M ^ (m + 2) := by ring

/-- Predicate packaging the transition equation and stack space invariant for `dsrEvalStep`. -/
private def dsrEvalInv {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit) (c d n i t : ℕ)
    (a : α) (rest : List (MultiTapeMachine.FiniteConfig k Bool Control Unit × ℕ)) (res : Bool) :
    Prop :=
  let clock := c * (n + 1) ^ d
  let init := (MultiTapeMachine.FiniteConfig.init machine.initial (enc a), clock)
  (dsrEvalStep machine c d)^[t] (init :: rest, res) =
    (((machine.answerStep (languageOracle (enc '' A)))^[i] init.1, clock - i) :: rest, res) ∧
  ∀ j ≤ t, ∃ extra,
    ((dsrEvalStep machine c d)^[j] (init :: rest, res)).1 = extra ++ rest ∧
    extra.length ≤ n + 1 ∧
    ∀ f ∈ extra, f.1.SpaceBound n clock 1 ∧ f.2 ≤ clock

private theorem dsrEvalInv_singleton_frame {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    {n r : ℕ} {a : α} (ha : (enc a).length = n) (hr : r ≤ c * (n + 1) ^ d)
    (rest : List (MultiTapeMachine.FiniteConfig k Bool Control Unit × ℕ)) :
    ∃ extra, (((machine.answerStep (languageOracle (enc '' A)))^[r]
        (MultiTapeMachine.FiniteConfig.init machine.initial (enc a)),
        c * (n + 1) ^ d - r) :: rest) = extra ++ rest ∧
      extra.length ≤ n + 1 ∧
      ∀ f ∈ extra, f.1.SpaceBound n (c * (n + 1) ^ d) 1 ∧ f.2 ≤ c * (n + 1) ^ d :=
  ⟨[_], rfl, by simp, fun f hf =>
    List.mem_singleton.mp hf ▸ ⟨dsrEvalStep_spaceBound_cfg machine ha hr, Nat.sub_le _ _⟩⟩

/-- Query-step splice in `dsrEvalStep_clock_ind`, combining the prefix run, recursive child run,
and child pop. -/
private theorem dsrEvalStep_query_step {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    {n M i t₁ t_b : ℕ} {a b : α} (ha : (enc a).length = n) (hM : c * (n + 1) ^ d + 2 ≤ M)
    (hi : i + 1 ≤ c * (n + 1) ^ d) (hm_lt : (enc b).length < n)
    (rest : List (MultiTapeMachine.FiniteConfig k Bool Control Unit × ℕ)) (res : Bool)
    (ht₁ : t₁ ≤ i * (if n = 0 then 1 else M ^ n + 1)) (ht_b : t_b + 1 ≤ M ^ ((enc b).length + 1))
    (hinv₁ : dsrEvalInv (enc := enc) (A := A) machine c d n i t₁ a rest res)
    (hpush : dsrEvalStep machine c d
        (((machine.answerStep (languageOracle (enc '' A)))^[i]
          (MultiTapeMachine.FiniteConfig.init machine.initial (enc a)),
          c * (n + 1) ^ d - i) :: rest, res) =
        ((MultiTapeMachine.FiniteConfig.init machine.initial (enc b),
          c * ((enc b).length + 1) ^ d) ::
          ((machine.answerStep (languageOracle (enc '' A)))^[i]
            (MultiTapeMachine.FiniteConfig.init machine.initial (enc a)),
            c * (n + 1) ^ d - i) :: rest, res))
    (hinv_b : dsrEvalInv (enc := enc) (A := A) machine c d (enc b).length
        (c * ((enc b).length + 1) ^ d) t_b b
        (((machine.answerStep (languageOracle (enc '' A)))^[i]
          (MultiTapeMachine.FiniteConfig.init machine.initial (enc a)),
          c * (n + 1) ^ d - i) :: rest) res)
    (hpop : dsrEvalStep machine c d
        (((machine.answerStep (languageOracle (enc '' A)))^[c * ((enc b).length + 1) ^ d]
          (MultiTapeMachine.FiniteConfig.init machine.initial (enc b)), 0) ::
          ((machine.answerStep (languageOracle (enc '' A)))^[i]
            (MultiTapeMachine.FiniteConfig.init machine.initial (enc a)),
            c * (n + 1) ^ d - i) :: rest, res) =
        (((machine.answerStep (languageOracle (enc '' A)))^[i + 1]
          (MultiTapeMachine.FiniteConfig.init machine.initial (enc a)),
          c * (n + 1) ^ d - (i + 1)) :: rest, res)) :
    ∃ t : ℕ, t ≤ (i + 1) * (if n = 0 then 1 else M ^ n + 1) ∧
      dsrEvalInv (enc := enc) (A := A) machine c d n (i + 1) t a rest res := by
  obtain ⟨heq₁, hsp₁⟩ := hinv₁
  obtain ⟨heq_b, hsp_b⟩ := hinv_b
  rw [Nat.sub_self] at heq_b
  let clock : ℕ → ℕ := fun m => c * (m + 1) ^ d
  let cfgOf (r : ℕ) := (machine.answerStep (languageOracle (enc '' A)))^[r]
    (MultiTapeMachine.FiniteConfig.init machine.initial (enc a))
  have hcm : clock (enc b).length ≤ clock n :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hm_lt.le 1) d)
  have hpow : M ^ ((enc b).length + 1) ≤ M ^ n := Nat.pow_le_pow_right (by omega) hm_lt
  refine ⟨t₁ + 1 + t_b + 1,
    by rw [ite_eq_right (by omega : n ≠ 0)] at ht₁ ⊢; rw [Nat.succ_mul]; omega,
    by rw [show t₁ + 1 + t_b + 1 = 1 + (t_b + (1 + t₁)) by omega,
        Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_add_apply, heq₁, Function.iterate_one, hpush, heq_b, hpop],
    fun j hj => ?_⟩
  rcases le_or_gt j t₁ with hj₁ | hj₁
  · exact hsp₁ j hj₁
  · rcases le_or_gt j (t₁ + 1 + t_b) with hj₂ | hj₂
    · rw [show j = (j - (t₁ + 1)) + (1 + t₁) by omega, Function.iterate_add_apply,
        Function.iterate_add_apply, heq₁, Function.iterate_one, hpush]
      obtain ⟨ex, hex_eq, hex_len, hex_sp⟩ := hsp_b (j - (t₁ + 1)) (by omega)
      refine ⟨ex ++ [(cfgOf i, clock n - i)], by simpa [List.append_assoc] using hex_eq,
        by simp; omega, fun f hf => ?_⟩
      rcases List.mem_append.mp hf with hf₁ | hf₂
      · exact ⟨(hex_sp f hf₁).1.mono hm_lt.le hcm le_rfl, (hex_sp f hf₁).2.trans hcm⟩
      · exact List.mem_singleton.mp hf₂ ▸
          ⟨dsrEvalStep_spaceBound_cfg machine ha (Nat.le_of_succ_le hi), Nat.sub_le _ _⟩
    · rw [show j = 1 + (t_b + (1 + t₁)) by omega, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_add_apply, heq₁, Function.iterate_one,
        hpush, heq_b, hpop]
      exact dsrEvalInv_singleton_frame (A := A) machine c d ha hi rest

/-- Inner clock-step induction for `dsrEvalStep_correct`, given the strong IH on shorter inputs. -/
private theorem dsrEvalStep_clock_ind {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    {program : α → WordQueryComp Unit Bool}
    (htree : ∀ a, machine.run (pure false) (fun op word => OracleComp.query (op, word))
      (c * ((enc a).length + 1) ^ d) (enc a) = encBool <$> program a)
    (hshort : ∀ a, ∀ q ∈ OracleComp.queriesWith (languageOracle (enc '' A)) (program a),
      ∃ b : α, q.2 = enc b ∧ (enc b).length < (enc a).length)
    (hdec : ∀ a, a ∈ A ↔
      OracleComp.interpret (m := Id) (languageOracle (enc '' A)) (program a) = true)
    {n M : ℕ} {a : α} (ha : (enc a).length = n) (hM : c * (n + 1) ^ d + 2 ≤ M)
    (ih : ∀ m < n, ∀ b : α, (enc b).length = m → c * (m + 1) ^ d + 2 ≤ M →
      ∀ (rest : List (MultiTapeMachine.FiniteConfig k Bool Control Unit × ℕ)) (res : Bool),
        ∃ t : ℕ, t + 1 ≤ M ^ (m + 1) ∧
          dsrEvalInv (enc := enc) (A := A) machine c d m (c * (m + 1) ^ d) t b rest res)
    (rest : List (MultiTapeMachine.FiniteConfig k Bool Control Unit × ℕ)) (res : Bool) :
    ∀ i ≤ c * (n + 1) ^ d, ∃ t : ℕ,
      t ≤ i * (if n = 0 then 1 else M ^ n + 1) ∧
      dsrEvalInv (enc := enc) (A := A) machine c d n i t a rest res := by
  classical
  let clock : ℕ → ℕ := fun m => c * (m + 1) ^ d
  let ans : Unit × List Bool → List Bool := languageOracle (enc '' A)
  let cfgOf (i : ℕ) :=
    (machine.answerStep ans)^[i] (MultiTapeMachine.FiniteConfig.init machine.initial (enc a))
  have hcm : ∀ {m₁ m₂}, m₁ ≤ m₂ → clock m₁ ≤ clock m₂ := fun hle =>
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hle 1) d)
  intro i hi
  induction i with
  | zero =>
    exact ⟨0, Nat.zero_le _, rfl, fun j hj =>
      Nat.le_zero.mp hj ▸ dsrEvalInv_singleton_frame (A := A) machine c d ha (Nat.zero_le _) rest⟩
  | succ i ihi =>
    obtain ⟨t₁, ht₁, hinv₁⟩ := ihi (Nat.le_of_succ_le hi)
    by_cases hpend : (machine.pendingQuery (cfgOf i)).isSome = true
    · have hmem_q : ((), machine.pendingRequest (cfgOf i)) ∈
          OracleComp.queriesWith ans (program a) := by
        have h1 := pendingRequest_mem_queriesWith_run machine ans (enc a) (ha ▸ hi) hpend
        rwa [htree a, OracleComp.queriesWith_map] at h1
      obtain ⟨b, hb_eq, hb_lt⟩ := hshort a _ hmem_q
      have hm_lt : (enc b).length < n := ha ▸ hb_lt
      obtain ⟨hpush, hpop⟩ :=
        dsrEvalStep_query_advance machine c d htree hdec hi hpend hb_eq hb_lt rest res
      obtain ⟨t_b, ht_b, hinv_b⟩ := ih (enc b).length hm_lt b rfl
        ((Nat.add_le_add_right (hcm hm_lt.le) 2).trans hM) ((cfgOf i, clock n - i) :: rest) res
      exact dsrEvalStep_query_step machine c d ha hM hi hm_lt rest res
        ht₁ ht_b hinv₁ hpush hinv_b hpop
    · obtain ⟨heq₁, hsp₁⟩ := hinv₁
      have hloc := dsrEvalStep_local_advance machine c d hi hpend rest res
      refine ⟨t₁ + 1, by split_ifs at ht₁ ⊢ <;> [omega;
          (rw [Nat.succ_mul]; have := Nat.le_add_left 1 (M ^ n); omega)],
        by rw [show t₁ + 1 = 1 + t₁ by omega, Function.iterate_add_apply, heq₁,
          Function.iterate_one, hloc], fun j hj => ?_⟩
      rcases le_or_gt j t₁ with hj₁ | hj₁
      · exact hsp₁ j hj₁
      · rw [show j = 1 + t₁ by omega, Function.iterate_add_apply, heq₁, Function.iterate_one, hloc]
        exact dsrEvalInv_singleton_frame (A := A) machine c d ha hi rest

/-- Strong-induction correctness, step bound, and stack-space bound for `dsrEvalStep`. -/
private theorem dsrEvalStep_correct {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    {program : α → WordQueryComp Unit Bool}
    (htree : ∀ a, machine.run (pure false) (fun op word => OracleComp.query (op, word))
      (c * ((enc a).length + 1) ^ d) (enc a) = encBool <$> program a)
    (hshort : ∀ a, ∀ q ∈ OracleComp.queriesWith (languageOracle (enc '' A)) (program a),
      ∃ b : α, q.2 = enc b ∧ (enc b).length < (enc a).length)
    (hdec : ∀ a, a ∈ A ↔
      OracleComp.interpret (m := Id) (languageOracle (enc '' A)) (program a) = true) :
    ∀ (n : ℕ) (a : α), (enc a).length = n →
      ∀ (M : ℕ), c * (n + 1) ^ d + 2 ≤ M →
      ∀ (rest : List (MultiTapeMachine.FiniteConfig k Bool Control Unit × ℕ)) (res : Bool),
        ∃ t : ℕ, t + 1 ≤ M ^ (n + 1) ∧
          dsrEvalInv (enc := enc) (A := A) machine c d n (c * (n + 1) ^ d) t a rest res := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a ha M hM rest res
    obtain ⟨t, ht, hinv⟩ := dsrEvalStep_clock_ind machine c d htree hshort hdec ha hM
      (fun m hm b hb hMb => ih m hm b hb M hMb) rest res (c * (n + 1) ^ d) le_rfl
    exact ⟨t, dsrEvalStep_time_bound hM ht, hinv⟩

private theorem dsrEvalStep_output_and_space {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) (c d cf : ℕ)
    {program : α → WordQueryComp Unit Bool}
    (htree : ∀ a, machine.run (pure false) (fun op word => OracleComp.query (op, word))
      (c * ((enc a).length + 1) ^ d) (enc a) = encBool <$> program a)
    (hshort : ∀ a, ∀ q ∈ OracleComp.queriesWith (languageOracle (enc '' A)) (program a),
      ∃ b : α, q.2 = enc b ∧ (enc b).length < (enc a).length)
    (hdec : ∀ a, a ∈ A ↔
      OracleComp.interpret (m := Id) (languageOracle (enc '' A)) (program a) = true)
    (hcf : ∀ inputSize steps answerSize
      (cfg : MultiTapeMachine.FiniteConfig k Bool Control Unit),
      cfg.SpaceBound inputSize steps answerSize →
      (encFiniteConfig cfg).length ≤ cf * (inputSize + steps + answerSize + 1))
    (a : α) :
    let clock := c * ((enc a).length + 1) ^ d
    let steps := 2 ^ ((clock + 2) * ((enc a).length + 1))
    let init := ([(MultiTapeMachine.FiniteConfig.init machine.initial (enc a), clock)], false)
    let encSt := encProd (encList (encProd
      (encFiniteConfig (k := k) (State := Control) (Oracle := Unit)) encUnary)) encBool
    ((dsrEvalStep machine c d)^[steps] init).2 = @decide (a ∈ A) (Classical.propDecidable _) ∧
    ∀ j ≤ steps, (encSt ((dsrEvalStep machine c d)^[j] init)).length ≤
      2 * (((enc a).length + 1) *
        (2 * (2 * (cf * ((enc a).length + clock + 1 + 1)) + 1 + clock) + 1)) + 2 := by
  classical
  intro clock steps init encSt
  obtain ⟨t, ht, heq, hsp⟩ :=
    dsrEvalStep_correct machine c d htree hshort hdec (enc a).length a rfl (clock + 2)
      le_rfl [] false
  rw [Nat.sub_self] at heq
  have hpow_le : (clock + 2) ^ ((enc a).length + 1) ≤ steps := by
    dsimp only [steps]; rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hout := decide_answerStep_output machine c d htree hdec a
  have hpop : (dsrEvalStep machine c d)^[t + 1] init = ([], decide (a ∈ A)) := by
    rw [show t + 1 = 1 + t by omega, Function.iterate_add_apply, heq, Function.iterate_one]
    dsimp only
    simp only [dsrEvalStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      List.tail_cons, List.isEmpty_nil]
    exact congrArg (Prod.mk []) hout
  have hafter (j : ℕ) (hj : t + 1 ≤ j) :
      (dsrEvalStep machine c d)^[j] init = ([], decide (a ∈ A)) := by
    rw [show j = (j - (t + 1)) + (t + 1) by omega, Function.iterate_add_apply, hpop]
    exact Function.iterate_fixed (dsrEvalStep_nil machine c d _) _
  refine ⟨by rw [hafter steps (ht.trans hpow_le)], fun j _ => ?_⟩
  rcases le_or_gt j t with hj | hj
  · obtain ⟨extra, hex_eq, hex_len, hex_sp⟩ := hsp j hj
    rw [List.append_nil] at hex_eq
    exact dsrEvalState_enc_le hcf (by rw [hex_eq]; exact hex_len) (by rw [hex_eq]; exact hex_sp)
  · rw [hafter j hj]
    exact dsrEvalState_enc_le hcf (Nat.zero_le _) (fun _ hmem => nomatch hmem)

/-- **Downward self-reducible sets lie in `PSPACE`** (Meyer–Paterson; Balcázar). An explicit-stack
depth-first evaluator simulates the downward self-reduction recursively with stack depth at most
`(enc a).length + 1`, requiring polynomial space and at most `2 ^ ((clock L + 2) * (L + 1))`
steps. -/
theorem DownwardSelfReducible.mem_PSPACE {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (h : DownwardSelfReducible enc A) : A ∈ PSPACE enc := by
  classical
  obtain ⟨program, hcert, hshort, hdec⟩ := h
  obtain ⟨k, Control, hfin, machine, c, d, htree⟩ := exists_ptm_tree_eq hcert
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Unit)
  let _ : Inhabited (List (MultiTapeMachine.FiniteConfig k Bool Control Unit × ℕ) × Bool) :=
    ⟨([], false)⟩
  let encFrame := encProd (encFiniteConfig (k := k) (State := Control) (Oracle := Unit)) encUnary
  let encSt := encProd (encList encFrame) encBool
  let clock : α → ℕ := fun a => c * ((enc a).length + 1) ^ d
  let exp : α → ℕ := fun a => (clock a + 2) * ((enc a).length + 1)
  let steps : α → ℕ := fun a => 2 ^ exp a
  let init : α → List (MultiTapeMachine.FiniteConfig k Bool Control Unit × ℕ) × Bool :=
    fun a => ([(MultiTapeMachine.FiniteConfig.init machine.initial (enc a), clock a)], false)
  let B : α → ℕ := fun a =>
    2 * (((enc a).length + 1) *
      (2 * (2 * (cf * ((enc a).length + clock a + 1 + 1)) + 1 + clock a) + 1)) + 2
  have hexp_pt : ComputableInPolyTime exp enc encUnary := by polytime [exp, clock]
  have hsteps_pt : ComputableInPolyTime steps enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp hexp_pt
  have hinit_pt : ComputableInPolyTime init enc encSt := by
    have hfi : ComputableInPolyTime
        (fun a => MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Unit)
          machine.initial (enc a)) enc encFiniteConfig :=
      ComputableInPolyTime.finiteConfig_init
        (ComputableInPolyTime.of_eq (f := enc) (encOut := encBits) fun _ => rfl) _
    polytime [init, clock]
  have hstep_ps : ComputableInPolySpace (dsrEvalStep machine c d) encSt encSt :=
    .of_polyTime (computableInPolyTime_dsrEvalStep machine c d)
  have hrun_ok (a : α) :=
    dsrEvalStep_output_and_space machine c d cf htree hshort hdec hcf a
  have hit := ComputableInPolySpace.iterate hsteps_pt (.of_polyTime hinit_pt) hstep_ps
    (B := B) (by growth_poly [B, clock]) fun a j hj => (hrun_ok a).2 j hj
  refine ⟨fun a => ((dsrEvalStep machine c d)^[steps a] (init a)).2,
    (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.snd _ _)).comp hit, fun a => ?_⟩
  dsimp only
  rw [(hrun_ok a).1, decide_eq_true_eq]

/-! ### Part 2a: Disjunctive and conjunctive downward self-reducible `P`-selective sets -/

/-- One compression step for a disjunctively downward self-reducible `P`-selective set:
state is `((decided, answer), current)`. -/
private def disjStep {α : Type} (r : α → ℕ) (q : α × ℕ → α) (base : α → Bool)
    (g : α × α → Bool) (s : (Bool × Bool) × α) : (Bool × Bool) × α :=
  if s.1.1 then s
  else if r s.2 = 0 then ((true, base s.2), s.2)
  else
    let a := s.2
    let tail := (List.range (r a - 1)).map fun i => q (a, i + 1)
    ((false, false), selectorWinner g (q (a, 0)) tail)

private theorem computableInPolyTime_disjStep {α : Type} {enc : α ↪ List Bool}
    {r : α → ℕ} {q : α × ℕ → α} {base : α → Bool} {g : α × α → Bool}
    (hr : ComputableInPolyTime r enc encUnary)
    (hq : ComputableInPolyTime q (encProd enc encUnary) enc)
    (hbase : ComputableInPolyTime base enc encBool)
    (hg : ComputableInPolyTime g (encProd enc enc) encBool) :
    ComputableInPolyTime (disjStep r q base g)
      (encProd (encProd encBool encBool) enc) (encProd (encProd encBool encBool) enc) := by
  let encSt := encProd (encProd encBool encBool) enc
  have hcur : ComputableInPolyTime (fun s : (Bool × Bool) × α => s.2) encSt enc :=
    ComputableInPolyTime.snd _ _
  have hq0 : ComputableInPolyTime (fun s : (Bool × Bool) × α => q (s.2, 0)) encSt enc := by
    polytime
  have htail : ComputableInPolyTime
      (fun s : (Bool × Bool) × α => (List.range (r s.2 - 1)).map fun i => q (s.2, i + 1))
      encSt (encList enc) := by
    have hrange : ComputableInPolyTime (fun s : (Bool × Bool) × α => List.range (r s.2 - 1))
        encSt (encList encUnary) := by polytime
    have hfn : ComputableInPolyTime (fun p : ((Bool × Bool) × α) × ℕ => q (p.1.2, p.2 + 1))
        (encProd encSt encUnary) enc := by polytime
    exact ComputableInPolyTime.mapWithInput hrange hfn
  have hwin : ComputableInPolyTime
      (fun s : (Bool × Bool) × α =>
        selectorWinner g (q (s.2, 0)) ((List.range (r s.2 - 1)).map fun i => q (s.2, i + 1)))
      encSt enc :=
    computableInPolyTime_selectorWinner hg hq0 htail
  unfold disjStep
  polytime

private theorem disjStep_invariant {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {r : α → ℕ} {q : α × ℕ → α} {base : α → Bool} {g : α × α → Bool}
    (hlen : ∀ a i, i < r a → (enc (q (a, i))).length < (enc a).length)
    (hA : ∀ a, a ∈ A ↔ if r a = 0 then base a = true else ∃ i < r a, q (a, i) ∈ A)
    (hsel : ∀ x y, (x ∈ A ∨ y ∈ A) → (if g (x, y) then x else y) ∈ A)
    (a : α) (i : ℕ) :
    let s := (disjStep r q base g)^[i] ((false, false), a)
    (enc s.2).length ≤ (enc a).length ∧
    (s.1.1 = true → (a ∈ A ↔ s.1.2 = true)) ∧
    (s.1.1 = false → (enc s.2).length + i ≤ (enc a).length ∧ (a ∈ A ↔ s.2 ∈ A)) := by
  induction i with
  | zero => exact ⟨le_rfl, fun h => by simp at h, fun _ => ⟨by simp, Iff.rfl⟩⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set s := (disjStep r q base g)^[i] ((false, false), a)
    obtain ⟨hsz, hdec, hundec⟩ := ih
    by_cases hd : s.1.1 = true
    · have hfix : disjStep r q base g s = s := by simp [disjStep, hd]
      rw [hfix]
      exact ⟨hsz, hdec, fun hf => by simp [hd] at hf⟩
    · have hdF : s.1.1 = false := Bool.eq_false_iff.mpr hd
      obtain ⟨hdist, hiff⟩ := hundec hdF
      by_cases hr0 : r s.2 = 0
      · have hst : disjStep r q base g s = ((true, base s.2), s.2) := by
          simp [disjStep, hdF, hr0]
        rw [hst]
        refine ⟨hsz, fun _ => hiff.trans (by simpa [hr0] using hA s.2),
          fun hf => by simp at hf⟩
      · let tail := (List.range (r s.2 - 1)).map fun j => q (s.2, j + 1)
        let win := selectorWinner g (q (s.2, 0)) tail
        have hst : disjStep r q base g s = ((false, false), win) := by
          simp only [disjStep, hdF, Bool.false_eq_true, ↓reduceIte, hr0, tail, win]
        have hmem : ∃ j < r s.2, win = q (s.2, j) := by
          rcases List.mem_cons.mp (selectorWinner_mem_cons g (q (s.2, 0)) tail) with h0 | htl
          · exact ⟨0, Nat.pos_of_ne_zero hr0, h0⟩
          · obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp htl
            have hjr := List.mem_range.mp hj
            exact ⟨j + 1, by omega, hjeq.symm⟩
        obtain ⟨j, hj, hwin_eq⟩ := hmem
        have hlt : (enc win).length < (enc s.2).length := hwin_eq ▸ hlen s.2 j hj
        have hwin_iff : s.2 ∈ A ↔ win ∈ A := by
          rw [hA s.2, ite_eq_right hr0]
          refine ⟨fun ⟨m, hm, hmA⟩ => selectorWinner_mem hsel (q (s.2, 0)) tail ?_,
            fun hw => ⟨j, hj, hwin_eq ▸ hw⟩⟩
          cases m with
          | zero => exact ⟨q (s.2, 0), List.mem_cons_self, hmA⟩
          | succ m =>
            exact ⟨q (s.2, m + 1), List.mem_cons_of_mem _
              (List.mem_map.mpr ⟨m, List.mem_range.mpr (by omega), rfl⟩), hmA⟩
        rw [hst]
        dsimp only
        exact ⟨by omega, fun hf => by simp at hf,
          fun _ => ⟨by omega, hiff.trans hwin_iff⟩⟩

/-- **Disjunctively downward self-reducible `P`-selective sets lie in `P`**, for every encoding:
at each step, fold the selector over the strictly shorter queries to keep a single equivalent
instance, terminating in at most `(enc a).length + 1` steps. -/
theorem DisjunctiveDownwardSelfReducible.mem_P_of_mem_PSel {α : Type} {enc : α ↪ List Bool}
    {A : Set α} (hdown : DisjunctiveDownwardSelfReducible enc A) (hPSel : A ∈ PSel enc) :
    A ∈ P enc := by
  obtain ⟨r, q, base, ⟨hr, hq, hbase⟩, hlen, hA⟩ := hdown
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 hPSel
  let encSt := encProd (encProd encBool encBool) enc
  let step := disjStep r q base g
  have hinv := disjStep_invariant hlen hA hsel
  have hit : ComputableInPolyTime (fun a => step^[(enc a).length + 1] ((false, false), a))
      enc encSt := by
    refine ComputableInPolyTime.iterate
      (by polytime : ComputableInPolyTime (fun a => (enc a).length + 1) enc encUnary)
      (by polytime : ComputableInPolyTime (fun a => ((false, false), a)) enc encSt)
      (computableInPolyTime_disjStep hr hq hbase hg)
      (bound := fun a => 9 + (enc a).length) (by growth_poly) fun a i _ => ?_
    have hsz := (hinv a i).1
    dsimp only [step]
    enc_len [encSt, length_encProd, encBool_apply]
  refine ⟨fun a => (step^[(enc a).length + 1] ((false, false), a)).1.2,
    (by polytime : ComputableInPolyTime (fun s : (Bool × Bool) × α => s.1.2) encSt encBool).comp
      hit, fun a => ?_⟩
  obtain ⟨_, hdec, hundec⟩ := hinv a ((enc a).length + 1)
  cases hflag : (step^[(enc a).length + 1] ((false, false), a)).1.1
  · exact absurd (hundec hflag).1 (by omega)
  · exact hdec hflag

/-- **Conjunctively downward self-reducible `P`-selective sets lie in `P`**, for every encoding,
by De Morgan duality with `DisjunctiveDownwardSelfReducible.mem_P_of_mem_PSel`. -/
theorem ConjunctiveDownwardSelfReducible.mem_P_of_mem_PSel {α : Type} {enc : α ↪ List Bool}
    {A : Set α} (hdown : ConjunctiveDownwardSelfReducible enc A) (hPSel : A ∈ PSel enc) :
    A ∈ P enc := by
  have hcompl : Aᶜ ∈ P enc :=
    (disjunctiveDownwardSelfReducible_iff_conjunctive_compl.mpr
      (by rwa [compl_compl])).mem_P_of_mem_PSel (compl_mem_PSel hPSel)
  simpa using compl_mem_P hcompl

/-! ### Part 2b: General downward self-reducible `P`-selective sets lie in `P` -/

/-- One step of the capped-query simulator: any pending query strictly shorter than `x` is answered
by `O x req` and recorded in `qs`; longer queries receive `false` and are not recorded. -/
private def btSimStep {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (O : List Bool → List Bool → Bool) (x : List Bool)
    (s : MultiTapeMachine.FiniteConfig k Bool Control Unit × List (List Bool)) :
    MultiTapeMachine.FiniteConfig k Bool Control Unit × List (List Bool) :=
  if (machine.pendingQuery s.1).isSome then
    let req := machine.pendingRequest s.1
    if req.length < x.length then
      (machine.receiveBit (s.1, O x req), req :: s.2)
    else
      (machine.receiveBit (s.1, false), s.2)
  else
    (machine.localStep s.1, s.2)

private def btSimRun {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (c d : ℕ) (O : List Bool → List Bool → Bool) (x : List Bool) :
    MultiTapeMachine.FiniteConfig k Bool Control Unit × List (List Bool) :=
  (btSimStep machine O x)^[c * (x.length + 1) ^ d]
    (MultiTapeMachine.FiniteConfig.init machine.initial x, [])

private theorem btSimStep_invariants {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (O : List Bool → List Bool → Bool)
    (x : List Bool) (i : ℕ) :
    let s := (btSimStep machine O x)^[i]
      (MultiTapeMachine.FiniteConfig.init machine.initial x, [])
    s.1.SpaceBound x.length i 1 ∧ s.2.length ≤ i ∧ ∀ q ∈ s.2, q.length < x.length := by
  induction i with
  | zero =>
    exact ⟨MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _, le_rfl,
      fun _ h => nomatch h⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set s := (btSimStep machine O x)^[i]
      (MultiTapeMachine.FiniteConfig.init machine.initial x, [])
    obtain ⟨hsb, hlen, hshort⟩ := ih
    dsimp only [btSimStep]
    by_cases hp : (machine.pendingQuery s.1).isSome = true
    · rw [ite_eq_left hp]
      by_cases hlt : (machine.pendingRequest s.1).length < x.length
      · rw [ite_eq_left hlt]
        have hstep : machine.receiveBit (s.1, O x (machine.pendingRequest s.1)) =
            machine.answerStep (fun q => [O x q.2]) s.1 := by
          have := machine.answerStep_bit (O x) s.1
          rw [ite_eq_left hp] at this
          exact this.symm
        refine ⟨hstep ▸ machine.spaceBound_answerStep (O x) hsb,
          by dsimp only; simp only [List.length_cons]; omega, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hmem
        · exact hlt
        · exact hshort q hmem
      · rw [ite_eq_right hlt]
        have hstep : machine.receiveBit (s.1, false) =
            machine.answerStep (fun _ => [false]) s.1 := by
          have := machine.answerStep_bit (fun _ => false) s.1
          rw [ite_eq_left hp] at this
          exact this.symm
        exact ⟨hstep ▸ machine.spaceBound_answerStep (fun _ => false) hsb,
          by dsimp only; omega, hshort⟩
    · rw [ite_eq_right hp]
      have hstep : machine.localStep s.1 = machine.answerStep (fun _ => [false]) s.1 := by
        have := machine.answerStep_bit (fun _ => false) s.1
        rw [ite_eq_right hp] at this
        exact this.symm
      exact ⟨hstep ▸ machine.spaceBound_answerStep (fun _ => false) hsb,
        by dsimp only; omega, hshort⟩

private theorem btSimStep_qs_mono {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (O : List Bool → List Bool → Bool)
    (x : List Bool) {i j : ℕ} (hij : i ≤ j) {q : List Bool}
    (hq : q ∈ ((btSimStep machine O x)^[i]
      (MultiTapeMachine.FiniteConfig.init machine.initial x, [])).2) :
    q ∈ ((btSimStep machine O x)^[j]
      (MultiTapeMachine.FiniteConfig.init machine.initial x, [])).2 := by
  induction hij with
  | refl => exact hq
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [btSimStep]
    split_ifs
    · exact List.mem_cons_of_mem _ ih
    · exact ih
    · exact ih

private theorem computableInPolyTime_btSimRun {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ) {O : List Bool → List Bool → Bool}
    (hO : ComputableInPolyTime (fun p : List Bool × List Bool => O p.1 p.2)
      (encProd encBits encBits) encBool) :
    ComputableInPolyTime (btSimRun machine c d O) encBits
      (encProd encFiniteConfig (encList encBits)) := by
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Unit)
  let encSt := encProd (encFiniteConfig (k := k) (State := Control) (Oracle := Unit))
    (encList encBits)
  have _ := pendingQuery_isSome_pt machine
  have _ := machine.pendingRequest_pt
  have _ := machine.receiveBit_pt
  have _ := machine.localStep_pt
  have hstep : ComputableInPolyTime
      (fun p : List Bool × (MultiTapeMachine.FiniteConfig k Bool Control Unit × List (List Bool)) =>
        btSimStep machine O p.1 p.2) (encProd encBits encSt) encSt := by
    unfold btSimStep
    polytime
  have hinit : ComputableInPolyTime
      (fun x : List Bool => (MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Unit)
        machine.initial x, ([] : List (List Bool)))) encBits encSt :=
    (ComputableInPolyTime.finiteConfig_init ComputableInPolyTime.id' machine.initial).prod
      (ComputableInPolyTime.const [])
  let T : List Bool → ℕ := fun x => c * (x.length + 1) ^ d
  let B : List Bool → ℕ := fun x =>
    2 * (cf * (x.length + T x + 2)) + 1 + T x * (2 * x.length + 1)
  refine ComputableInPolyTime.iterateWith (par := id) (count := T)
    (init := fun x => (MultiTapeMachine.FiniteConfig.init machine.initial x, []))
    (step := btSimStep machine O) ComputableInPolyTime.id' (by polytime [T]) hinit hstep
    (bound := B) (by growth_poly [B, T]) fun x i hi => ?_
  set st := (btSimStep machine O x)^[i]
    (MultiTapeMachine.FiniteConfig.init machine.initial x, [])
  obtain ⟨hsb, hlen, hshort⟩ := btSimStep_invariants machine O x i
  have hcfg_le : (encFiniteConfig st.1).length ≤ cf * (x.length + T x + 2) :=
    hcf x.length (T x) 1 st.1 (hsb.mono le_rfl hi le_rfl)
  have hqs_le : (encList encBits st.2).length ≤ T x * (2 * x.length + 1) :=
    (length_encList_le encBits st.2 (b := x.length) fun q hq =>
      (hshort q hq).le).trans (Nat.mul_le_mul_right _ (hlen.trans hi))
  change (encProd encFiniteConfig (encList encBits) st).length ≤ B x
  simp only [length_encProd]
  dsimp only [B]
  omega

/-- If two oracles agree on all queries recorded by `btSimRun O₁ x`, they produce identical
simulations on `x`. -/
private theorem btSimRun_eq_of_agree {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    (O₁ O₂ : List Bool → List Bool → Bool) (x : List Bool)
    (hagree : ∀ q ∈ (btSimRun machine c d O₁ x).2, O₂ x q = O₁ x q) :
    btSimRun machine c d O₂ x = btSimRun machine c d O₁ x := by
  let T := c * (x.length + 1) ^ d
  suffices ∀ i ≤ T,
      (btSimStep machine O₂ x)^[i] (MultiTapeMachine.FiniteConfig.init machine.initial x, []) =
      (btSimStep machine O₁ x)^[i] (MultiTapeMachine.FiniteConfig.init machine.initial x, []) by
    exact this T le_rfl
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hi)]
    set s := (btSimStep machine O₁ x)^[i]
      (MultiTapeMachine.FiniteConfig.init machine.initial x, [])
    dsimp only [btSimStep]
    split_ifs with hp hlt
    · have hmem_succ : machine.pendingRequest s.1 ∈
          ((btSimStep machine O₁ x)^[i + 1]
            (MultiTapeMachine.FiniteConfig.init machine.initial x, [])).2 := by
        rw [Function.iterate_succ_apply']
        simp [btSimStep, hp, hlt, s]
      rw [hagree _ (btSimStep_qs_mono machine O₁ x hi hmem_succ)]
    · rfl
    · rfl

/-- If `O` agrees with the true oracle `A` on every query recorded by `btSimRun O x`, then the
simulated output equals the true acceptance of `x ∈ A`. -/
private theorem btSimRun_out_eq_true_iff_of_agree {k : ℕ} {Control : Type} {A : Set (List Bool)}
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    {program : List Bool → WordQueryComp Unit Bool}
    (htree : ∀ x, machine.run (pure false) (fun op word => OracleComp.query (op, word))
      (c * (x.length + 1) ^ d) x = encBool <$> program x)
    (hshort : ∀ x, ∀ q ∈ OracleComp.queriesWith (languageOracle A) (program x),
      q.2.length < x.length)
    (hdec : ∀ x, x ∈ A ↔ OracleComp.interpret (m := Id) (languageOracle A) (program x) = true)
    (O : List Bool → List Bool → Bool) (x : List Bool)
    (hagree : ∀ q ∈ (btSimRun machine c d O x).2, O x q = true ↔ q ∈ A) :
    decide ((btSimRun machine c d O x).1.tapes.output = [true]) = true ↔ x ∈ A := by
  classical
  let T := c * (x.length + 1) ^ d
  have hcfg_eq : ∀ i ≤ T,
      ((btSimStep machine O x)^[i] (MultiTapeMachine.FiniteConfig.init machine.initial x, [])).1 =
      (machine.answerStep (languageOracle A))^[i]
        (MultiTapeMachine.FiniteConfig.init machine.initial x) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have heq_i := ih (Nat.le_of_succ_le hi)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', answerStep_languageOracle_eq]
      set s := (btSimStep machine O x)^[i]
        (MultiTapeMachine.FiniteConfig.init machine.initial x, [])
      by_cases hp : (machine.pendingQuery s.1).isSome = true
      · have hpend_A : (machine.pendingQuery ((machine.answerStep (languageOracle A))^[i]
            (MultiTapeMachine.FiniteConfig.init machine.initial x))).isSome = true := heq_i ▸ hp
        have hmem_q : ((), machine.pendingRequest s.1) ∈
            OracleComp.queriesWith (languageOracle A) (program x) := by
          have h1 := pendingRequest_mem_queriesWith_run machine (languageOracle A) x hi hpend_A
          rw [htree x, OracleComp.queriesWith_map] at h1
          exact heq_i.symm ▸ h1
        have hlt : (machine.pendingRequest s.1).length < x.length := hshort x _ hmem_q
        have hmem_T : machine.pendingRequest s.1 ∈ (btSimRun machine c d O x).2 :=
          btSimStep_qs_mono machine O x hi (by
            rw [Function.iterate_succ_apply']; simp [btSimStep, hp, hlt, s])
        have hO_eq : O x (machine.pendingRequest s.1) =
            decide (machine.pendingRequest s.1 ∈ A) :=
          Bool.eq_iff_iff.mpr ((hagree _ hmem_T).trans decide_eq_true_iff.symm)
        simp only [btSimStep, ite_eq_left hp, ite_eq_left hlt, hO_eq, ← heq_i]
      · simp only [btSimStep, ite_eq_right hp, ← heq_i]
  have hout := decide_answerStep_output (enc := encBits) machine c d
    (fun a => htree a) (fun a => by simpa [Set.image_id] using hdec a) x
  simpa [btSimRun, T, hcfg_eq T le_rfl, Set.image_id] using congrArg (· = true) hout

/-- One Buhrman–Torenvliet compression step on bitstrings: state is `((decided, answer), x)`. -/
private def btStep {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (c d : ℕ) (g : List Bool × List Bool → Bool) (s : (Bool × Bool) × List Bool) :
    (Bool × Bool) × List Bool :=
  if s.1.1 then s
  else
    let x := s.2
    let oC : List Bool → List Bool → Bool := fun u q => selectorCovers g q u
    let oB : List Bool → List Bool → Bool := fun u q => !selectorCovers g u q
    let runC := btSimRun machine c d oC x
    if !decide (runC.1.tapes.output = [true]) then
      let F := runC.2.filter (!oC x ·)
      if F.isEmpty then ((true, false), x)
      else ((false, false), selectorWinner g (F.headD []) F.tail)
    else
      let runB := btSimRun machine c d oB x
      if decide (runB.1.tapes.output = [true]) then
        let T := runB.2.filter (oB x ·)
        if T.isEmpty then ((true, true), x)
        else ((false, false), selectorLoser g (T.headD []) T.tail)
      else
        let D := runB.2.filter fun q => oC x q && !oB x q
        if D.isEmpty then ((true, false), x)
        else ((false, false), D.headD [])

private theorem computableInPolyTime_btStep {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    {g : List Bool × List Bool → Bool}
    (hg : ComputableInPolyTime g (encProd encBits encBits) encBool) :
    ComputableInPolyTime (btStep machine c d g)
      (encProd (encProd encBool encBool) encBits) (encProd (encProd encBool encBool) encBits) := by
  let encSt := encProd (encProd encBool encBool) encBits
  let oC : List Bool → List Bool → Bool := fun u q => selectorCovers g q u
  let oB : List Bool → List Bool → Bool := fun u q => !selectorCovers g u q
  have hoC : ComputableInPolyTime (fun p : List Bool × List Bool => oC p.1 p.2)
      (encProd encBits encBits) encBool := by unfold oC selectorCovers; polytime
  have hoB : ComputableInPolyTime (fun p : List Bool × List Bool => oB p.1 p.2)
      (encProd encBits encBits) encBool := by unfold oB selectorCovers; polytime
  have hrunC := (computableInPolyTime_btSimRun machine c d hoC).comp
    (ComputableInPolyTime.snd (encProd encBool encBool) encBits)
  have hrunB := (computableInPolyTime_btSimRun machine c d hoB).comp
    (ComputableInPolyTime.snd (encProd encBool encBool) encBits)
  have hF : ComputableInPolyTime
      (fun s : (Bool × Bool) × List Bool => (btSimRun machine c d oC s.2).2.filter (!oC s.2 ·))
      encSt (encList encBits) :=
    ComputableInPolyTime.filterWithInput ((ComputableInPolyTime.snd _ _).comp hrunC)
      (by polytime)
  have hT : ComputableInPolyTime
      (fun s : (Bool × Bool) × List Bool => (btSimRun machine c d oB s.2).2.filter (oB s.2 ·))
      encSt (encList encBits) :=
    ComputableInPolyTime.filterWithInput ((ComputableInPolyTime.snd _ _).comp hrunB)
      (by polytime)
  have hD : ComputableInPolyTime
      (fun s : (Bool × Bool) × List Bool =>
        (btSimRun machine c d oB s.2).2.filter fun q => oC s.2 q && !oB s.2 q)
      encSt (encList encBits) :=
    ComputableInPolyTime.filterWithInput ((ComputableInPolyTime.snd _ _).comp hrunB)
      (by polytime)
  have _ := computableInPolyTime_selectorWinner hg
    (ComputableInPolyTime.listHeadDWithInput hF (ComputableInPolyTime.const []))
    ((ComputableInPolyTime.listTail encBits).comp hF)
  have _ := computableInPolyTime_selectorLoser hg
    (ComputableInPolyTime.listHeadDWithInput hT (ComputableInPolyTime.const []))
    ((ComputableInPolyTime.listTail encBits).comp hT)
  have _ := ComputableInPolyTime.listHeadDWithInput hD (ComputableInPolyTime.const [])
  unfold btStep
  polytime

private theorem btStep_spec_branch {k : ℕ} {Control : Type} {A T : Set (List Bool)}
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    {O : List Bool → List Bool → Bool} {gT : List Bool × List Bool → Bool} {ans : Bool}
    (hselT : ∀ u v, u ∈ T ∨ v ∈ T → (if gT (u, v) then u else v) ∈ T)
    (hTA : ∀ z, z ∈ T ↔ (z ∈ A ↔ ans = false))
    {x : List Bool} {pred : List Bool → Bool}
    (hpred : ∀ q, pred q = !selectorCovers gT q x)
    (hagree_false : ∀ q ∈ (btSimRun machine c d O x).2, pred q = false → x ∈ T →
      (O x q = true ↔ q ∈ A))
    (hdiff_mem : ∀ q, pred q = true → ¬(O x q = true ↔ q ∈ A) → q ∈ T)
    (hbad : x ∈ T → ¬ ∀ q ∈ (btSimRun machine c d O x).2, O x q = true ↔ q ∈ A) :
    let run := btSimRun machine c d O x
    let L := run.2.filter pred
    let s' : (Bool × Bool) × List Bool :=
      if L.isEmpty then ((true, ans), x)
      else ((false, false), selectorWinner gT (L.headD []) L.tail)
    (s'.1.1 = true → s'.2 = x ∧ (x ∈ A ↔ s'.1.2 = true)) ∧
    (s'.1.1 = false → s'.2.length < x.length ∧ (x ∈ A ↔ s'.2 ∈ A)) := by
  let run := btSimRun machine c d O x
  have hshort_run : ∀ q ∈ run.2, q.length < x.length :=
    (btSimStep_invariants machine O x (c * (x.length + 1) ^ d)).2.2
  dsimp only
  cases hL : run.2.filter pred with
  | nil =>
    refine ⟨fun _ => ⟨rfl, ?_⟩, fun h => by simp at h⟩
    have hxNT : x ∉ T := fun hxT => hbad hxT fun q hq =>
      hagree_false q hq (Bool.eq_false_iff.mpr fun ht => by
        have := List.mem_filter.mpr ⟨hq, ht⟩; rw [hL] at this; exact List.not_mem_nil this) hxT
    cases ans <;> simpa [hTA] using hxNT
  | cons q₀ rest =>
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    let w := selectorWinner gT q₀ rest
    have hw_L : w ∈ run.2.filter pred := hL ▸ selectorWinner_mem_cons gT q₀ rest
    have hw_run : w ∈ run.2 := (List.mem_filter.mp hw_L).1
    have hpred_w : pred w = true := (List.mem_filter.mp hw_L).2
    have hTw : x ∈ T ↔ w ∈ T := ⟨fun hxT => by
      have hna := hbad hxT
      simp only [not_forall] at hna
      obtain ⟨q, hq_run, hdiff⟩ := hna
      have hpq : pred q = true := Bool.eq_true_of_not_eq_false fun hf =>
        hdiff (hagree_false q hq_run hf hxT)
      have hq_L : q ∈ q₀ :: rest := hL ▸ List.mem_filter.mpr ⟨hq_run, hpq⟩
      exact selectorWinner_mem hselT q₀ rest ⟨q, hq_L, hdiff_mem q hpq hdiff⟩, fun hwT => by
      have hncov : selectorCovers gT w x ≠ true := by
        simpa [hpred w] using hpred_w
      exact selectorCovers_mem hselT ((selectorCovers_total gT x w).resolve_right hncov) hwT⟩
    refine ⟨hshort_run w hw_run, ?_⟩
    cases ans
    · simpa [hTA, w] using hTw
    · exact not_iff_not.mp (by simpa [hTA, w] using hTw)

private theorem btStep_spec_outB_false {k : ℕ} {Control : Type} {A : Set (List Bool)}
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    {g : List Bool × List Bool → Bool}
    (hsel : ∀ u v, u ∈ A ∨ v ∈ A → (if g (u, v) then u else v) ∈ A) {x : List Bool}
    (houtC : decide ((btSimRun machine c d (fun u q => selectorCovers g q u) x).1.tapes.output =
      [true]) = true)
    (houtB : decide ((btSimRun machine c d (fun u q => !selectorCovers g u q) x).1.tapes.output =
      [true]) ≠ true) :
    let oC : List Bool → List Bool → Bool := fun u q => selectorCovers g q u
    let oB : List Bool → List Bool → Bool := fun u q => !selectorCovers g u q
    let D := (btSimRun machine c d oB x).2.filter fun q => oC x q && !oB x q
    let s' : (Bool × Bool) × List Bool :=
      if D.isEmpty then ((true, false), x) else ((false, false), D.headD [])
    (s'.1.1 = true → s'.2 = x ∧ (x ∈ A ↔ s'.1.2 = true)) ∧
    (s'.1.1 = false → s'.2.length < x.length ∧ (x ∈ A ↔ s'.2 ∈ A)) := by
  let oC : List Bool → List Bool → Bool := fun u q => selectorCovers g q u
  let oB : List Bool → List Bool → Bool := fun u q => !selectorCovers g u q
  let runB := btSimRun machine c d oB x
  have hB_short : ∀ q ∈ runB.2, q.length < x.length :=
    (btSimStep_invariants machine oB x (c * (x.length + 1) ^ d)).2.2
  dsimp only
  cases hD : runB.2.filter (fun q => oC x q && !oB x q) with
  | nil =>
    exfalso
    have hagree : ∀ q ∈ runB.2, oC x q = oB x q := fun q hq => by
      cases hbq : oB x q
      · cases hcq : oC x q
        · rfl
        · have hmem : q ∈ runB.2.filter (fun q => oC x q && !oB x q) :=
            List.mem_filter.mpr ⟨hq, by simp [hcq, hbq]⟩
          rw [hD] at hmem; exact absurd hmem List.not_mem_nil
      · have hncov : selectorCovers g x q ≠ true := by
          intro ht; have : (!selectorCovers g x q) = true := hbq; rw [ht] at this; cases this
        exact (selectorCovers_total g x q).resolve_left hncov
    exact houtB
      (by simpa [runB, oB, oC, btSimRun_eq_of_agree machine c d oB oC x hagree] using houtC)
  | cons q₀ rest =>
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    have hmem_D : q₀ ∈ runB.2.filter (fun q => oC x q && !oB x q) := hD ▸ List.mem_cons_self
    have hboth := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hmem_D).2
    exact ⟨hB_short _ (List.mem_filter.mp hmem_D).1,
      (selectorCovers_iff hsel hboth.1 (by simpa [oB] using hboth.2)).symm⟩

/-- Soundness of one Buhrman–Torenvliet step: from an undecided word `x`, `btStep` either decides
`x ∈ A` directly or moves to a strictly shorter word `q` with `x ∈ A ↔ q ∈ A`. -/
private theorem btStep_spec {k : ℕ} {Control : Type} {A : Set (List Bool)}
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    {program : List Bool → WordQueryComp Unit Bool}
    (htree : ∀ x, machine.run (pure false) (fun op word => OracleComp.query (op, word))
      (c * (x.length + 1) ^ d) x = encBool <$> program x)
    (hshort : ∀ x, ∀ q ∈ OracleComp.queriesWith (languageOracle A) (program x),
      q.2.length < x.length)
    (hdec : ∀ x, x ∈ A ↔ OracleComp.interpret (m := Id) (languageOracle A) (program x) = true)
    {g : List Bool × List Bool → Bool}
    (hsel : ∀ u v, u ∈ A ∨ v ∈ A → (if g (u, v) then u else v) ∈ A) (x : List Bool) :
    let s' := btStep machine c d g ((false, false), x)
    (s'.1.1 = true → s'.2 = x ∧ (x ∈ A ↔ s'.1.2 = true)) ∧
    (s'.1.1 = false → s'.2.length < x.length ∧ (x ∈ A ↔ s'.2 ∈ A)) := by
  let oC : List Bool → List Bool → Bool := fun u q => selectorCovers g q u
  let oB : List Bool → List Bool → Bool := fun u q => !selectorCovers g u q
  dsimp only [btStep, Bool.false_eq_true, ↓reduceIte]
  by_cases houtC : decide ((btSimRun machine c d oC x).1.tapes.output = [true]) = true
  · dsimp only [oC] at houtC
    simp only [houtC, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases houtB : decide ((btSimRun machine c d oB x).1.tapes.output = [true]) = true
    · dsimp only [oB] at houtB
      simp only [houtB, ↓reduceIte]
      have hselC : ∀ u v, u ∈ Aᶜ ∨ v ∈ Aᶜ → (if !g (u, v) then u else v) ∈ Aᶜ := by
        intro u v huv; by_cases hgb : g (u, v) = true
        · simpa [hgb] using fun hy : v ∈ A =>
            huv.elim (· (by simpa [hgb] using hsel u v (.inr hy))) (· hy)
        · simpa [hgb] using fun hx : u ∈ A =>
            huv.elim (· hx) (· (by simpa [hgb] using hsel u v (.inl hx)))
      have hspec := btStep_spec_branch (A := A) (T := Aᶜ) machine c d (O := oB)
        (gT := fun p => !g p) (ans := true) hselC (fun z => by simp) (pred := fun q => oB x q)
        (fun q => by simp [oB, selectorCovers, Bool.or_comm])
        (fun q _ hqF hxNA => iff_of_false (by simp [hqF])
          (selectorCovers_notMem hsel (by simpa [oB] using hqF) hxNA))
        (fun q hqT hdiff => fun hqA => hdiff (iff_of_true hqT hqA))
        (fun hxNA hagree => hxNA
          ((btSimRun_out_eq_true_iff_of_agree machine c d htree hshort hdec oB x hagree).mp houtB))
      simpa [selectorLoser, oB] using hspec
    · dsimp only [oB] at houtB
      rw [ite_eq_right houtB]
      exact btStep_spec_outB_false machine c d hsel houtC houtB
  · have houtCF : decide ((btSimRun machine c d oC x).1.tapes.output = [true]) = false :=
      Bool.eq_false_iff.mpr houtC
    dsimp only [oC] at houtC houtCF
    simp only [houtCF, Bool.not_false, ↓reduceIte]
    exact btStep_spec_branch (A := A) (T := A) machine c d (O := oC) (gT := g) (ans := false)
      hsel (fun z => by simp) (pred := fun q => !oC x q) (fun _ => rfl)
      (fun q _ hqF hxA => iff_of_true (by simpa using hqF)
        (selectorCovers_mem hsel (by simpa [oC] using hqF) hxA))
      (fun q hqT hdiff => Classical.byContradiction fun hqNA =>
        hdiff (iff_of_false (by simpa using hqT) hqNA))
      (fun hxA hagree => houtC
        ((btSimRun_out_eq_true_iff_of_agree machine c d htree hshort hdec oC x hagree).mpr hxA))

/-- **Downward self-reducible `P`-selective sets lie in `P`** (Buhrman–Torenvliet; see
[HemaspaandraTorenvliet2003]). Iterating the two-oracle compression step `btStep` at most
`x.length + 1` times decides `x ∈ A` in polynomial time. -/
theorem DownwardSelfReducible.mem_P_of_mem_PSel {A : Set (List Bool)}
    (hdown : DownwardSelfReducible encBits A) (hPSel : A ∈ PSel encBits) : A ∈ P encBits := by
  obtain ⟨program, hcert, hshort, hdec⟩ := downwardSelfReducible_bits_iff.mp hdown
  obtain ⟨k, Control, hfin, machine, c, d, htree⟩ := exists_ptm_tree_eq hcert
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 hPSel
  let encSt := encProd (encProd encBool encBool) encBits
  let step := btStep machine c d g
  have hinv : ∀ (x : List Bool) (i : ℕ),
      let s := step^[i] ((false, false), x)
      s.2.length ≤ x.length ∧
      (s.1.1 = true → (x ∈ A ↔ s.1.2 = true)) ∧
      (s.1.1 = false → s.2.length + i ≤ x.length ∧ (x ∈ A ↔ s.2 ∈ A)) := by
    intro x i
    induction i with
    | zero => exact ⟨le_rfl, fun h => by simp at h, fun _ => ⟨by simp, Iff.rfl⟩⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      set s := step^[i] ((false, false), x)
      obtain ⟨hsz, hd_ok, hu_ok⟩ := ih
      by_cases hd : s.1.1 = true
      · have hfix : step s = s := by simp [step, btStep, hd]
        rw [hfix]
        exact ⟨hsz, hd_ok, fun hf => by simp [hd] at hf⟩
      · have hdF : s.1.1 = false := Bool.eq_false_iff.mpr hd
        obtain ⟨hdist, hiff⟩ := hu_ok hdF
        have hstep_eq : step s = btStep machine c d g ((false, false), s.2) := by
          simp [step, btStep, hdF]
        rw [hstep_eq]
        obtain ⟨hd', hu'⟩ := btStep_spec machine c d htree hshort hdec hsel s.2
        cases hflag : (btStep machine c d g ((false, false), s.2)).1.1
        · obtain ⟨hlt, hiff'⟩ := hu' hflag
          exact ⟨by omega, fun h => by simp [hflag] at h, fun _ => ⟨by omega, hiff.trans hiff'⟩⟩
        · obtain ⟨heq, hiff'⟩ := hd' hflag
          exact ⟨by rw [heq]; exact hsz, fun _ => hiff.trans hiff',
            fun h => by simp [hflag] at h⟩
  have hit : ComputableInPolyTime (fun x : List Bool => step^[x.length + 1] ((false, false), x))
      encBits encSt := by
    refine ComputableInPolyTime.iterate
      (by polytime : ComputableInPolyTime (fun x : List Bool => x.length + 1) encBits encUnary)
      (by polytime : ComputableInPolyTime (fun x : List Bool => ((false, false), x)) encBits encSt)
      (computableInPolyTime_btStep machine c d hg)
      (bound := fun x => 9 + x.length) (by growth_poly) fun x i _ => ?_
    have hsz := (hinv x i).1
    enc_len [encSt, length_encProd, encBool_apply, encBits_apply]
  refine ⟨fun x => (step^[x.length + 1] ((false, false), x)).1.2,
    (by polytime : ComputableInPolyTime (fun s : (Bool × Bool) × List Bool => s.1.2)
      encSt encBool).comp hit, fun x => ?_⟩
  obtain ⟨_, hd_ok, hu_ok⟩ := hinv x (x.length + 1)
  cases hflag : (step^[x.length + 1] ((false, false), x)).1.1
  · exact absurd (hu_ok hflag).1 (by omega)
  · exact hd_ok hflag

/-- Exact bitstring characterization: `P` is the intersection of downward self-reducible sets and
`P`-selective sets. -/
theorem mem_P_iff_downwardSelfReducible_and_mem_PSel {A : Set (List Bool)} :
    A ∈ P encBits ↔ DownwardSelfReducible encBits A ∧ A ∈ PSel encBits :=
  ⟨fun h => ⟨DownwardSelfReducible.of_mem_P h, P_subset_PSel h⟩,
    fun ⟨hd, hs⟩ => hd.mem_P_of_mem_PSel hs⟩

/-- If `A ∈ PSel enc` and `Set.range enc ∈ P encBits`, then `enc '' A ∈ PSel encBits`. -/
theorem PSel.image_mem_PSel_of_range_mem_P {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ PSel enc) (hrange : Set.range enc ∈ P encBits) : enc '' A ∈ PSel encBits := by
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 hA
  obtain ⟨isValid, hisValid, hV⟩ := hrange
  obtain ⟨gBits, hgBits, hgEq⟩ := ComputableInPolyTime.exists_bool_extension hg
  let gImg (p : List Bool × List Bool) : Bool :=
    if isValid p.1 then
      if isValid p.2 then gBits (encProd encBits encBits p) else true
    else false
  have hgImg : ComputableInPolyTime gImg (encProd encBits encBits) encBool := by
    have h1 : ComputableInPolyTime
        (fun p : List Bool × List Bool => gBits (encProd encBits encBits p))
        (encProd encBits encBits) encBool :=
      hgBits.comp (ComputableInPolyTime.of_eq fun _ => rfl)
    unfold gImg
    polytime
  refine mem_PSel_iff_bool.2 ⟨gImg, hgImg, fun u v huv => ?_⟩
  by_cases hu : isValid u = true
  · obtain ⟨a, rfl⟩ := (hV u).mpr hu
    by_cases hv : isValid v = true
    · obtain ⟨b, rfl⟩ := (hV v).mpr hv
      have hgb : gImg (enc a, enc b) = g (a, b) := by
        simpa [gImg, hu, hv, encProd_apply] using hgEq (a, b)
      have hab : a ∈ A ∨ b ∈ A :=
        huv.imp (enc.injective.mem_set_image.mp) (enc.injective.mem_set_image.mp)
      have hpick := hsel a b hab
      rw [hgb]
      cases hgab : g (a, b) <;> simpa [hgab] using Set.mem_image_of_mem enc hpick
    · have hvN : v ∉ enc '' A := fun ⟨b, _, hb⟩ => hv ((hV v).mp ⟨b, hb⟩)
      simpa [gImg, hu, hv] using huv.resolve_right hvN
  · have huN : u ∉ enc '' A := fun ⟨a, _, ha⟩ => hu ((hV u).mp ⟨a, ha⟩)
    simpa [gImg, hu] using huv.resolve_left huN

/-- If `A` is downward self-reducible under `enc` and `Set.range enc ∈ P encBits`, then `enc '' A`
is downward self-reducible on bitstrings. -/
theorem DownwardSelfReducible.image_of_range_mem_P {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hdown : DownwardSelfReducible enc A) (hrange : Set.range enc ∈ P encBits) :
    DownwardSelfReducible encBits (enc '' A) := by
  obtain ⟨program, hcert, hshort, hdec⟩ := hdown
  obtain ⟨isValid, hisValid, hV⟩ := hrange
  obtain ⟨k, Control, hfin, machine, c, d, htree⟩ := exists_ptm_tree_eq hcert
  let progBits (w : List Bool) : WordQueryComp Unit Bool :=
    if isValid w then
      (fun out => decide (out = [true])) <$>
        machine.run (pure false) (fun op word => OracleComp.query (op, word))
          (c * (w.length + 1) ^ d) w
    else pure false
  refine downwardSelfReducible_bits_iff.mpr ⟨progBits, ?_, fun w q hq => ?_, fun w => ?_⟩
  · have hrun_pt : IsOraclePolyTimeOn encBits encBits (fun w =>
        machine.run (pure false) (fun op word => OracleComp.query (op, word))
          (c * (w.length + 1) ^ d) w) := by
      refine ⟨inferInstance, k, Control, hfin, machine.withCoin false, c, d, fun w => ?_⟩
      simp only [coe_encBits, id_map]
      exact (MultiTapePTM.run_withCoin machine false
        (fun (op : Unit) (word : List Bool) =>
          (OracleComp.query (op, word) : WordQueryComp Unit (List Bool)))
        (c * (w.length + 1) ^ d) w).symm
    have hrun_ppt := hrun_pt.isOraclePPTOn
    refine IsOraclePPTOn.isOraclePolyTimeOn ?_
    have hstep : IsOraclePPTOn encBits encBool (fun w =>
        if isValid w then
          (fun out => decide (out = [true])) <$>
            OracleComp.interpret ProbOracleComp.query
              (machine.run (pure false) (fun op word => OracleComp.query (op, word))
                (c * (w.length + 1) ^ d) w)
        else pure false) := by
      realize_ppt
    refine hstep.congr fun w State oracle s => ?_
    unfold progBits
    split_ifs <;> simp only [OracleComp.interpret_map, OracleComp.interpret_pure]
  · unfold progBits at hq
    split_ifs at hq with hv
    · obtain ⟨a, rfl⟩ := (hV w).mpr hv
      rw [OracleComp.queriesWith_map, htree a, OracleComp.queriesWith_map] at hq
      obtain ⟨b, hb, hlt⟩ := hshort a q hq
      exact hb ▸ hlt
    · simp only [OracleComp.queriesWith_pure, List.not_mem_nil] at hq
  · unfold progBits
    split_ifs with hv
    · obtain ⟨a, rfl⟩ := (hV w).mpr hv
      rw [enc.injective.mem_set_image, OracleComp.interpret_map, htree a,
        OracleComp.interpret_map, hdec a]
      cases OracleComp.interpret (m := Id) (languageOracle (enc '' A)) (program a) <;>
        simp [encBool_apply]
    · change w ∈ enc '' A ↔ false = true
      simp only [Bool.false_eq_true, iff_false]
      rintro ⟨a, _, rfl⟩
      exact hv ((hV (enc a)).mp ⟨a, rfl⟩)

/-- **General downward self-reducible `P`-selective sets lie in `P`** for every encoding whose
range is decidable in `P`. -/
theorem DownwardSelfReducible.mem_P_of_mem_PSel_of_range_mem_P {α : Type} {enc : α ↪ List Bool}
    {A : Set α} (hdown : DownwardSelfReducible enc A) (hPSel : A ∈ PSel enc)
    (hrange : Set.range enc ∈ P encBits) : A ∈ P enc := by
  have himg : enc '' A ∈ P encBits :=
    (hdown.image_of_range_mem_P hrange).mem_P_of_mem_PSel
      (PSel.image_mem_PSel_of_range_mem_P hPSel hrange)
  exact PolyTimeReducible.mem_P ⟨enc, ComputableInPolyTime.of_eq fun _ => rfl,
    fun a => enc.injective.mem_set_image.symm⟩ himg

/-! ### Concrete witness: `SAT` is (disjunctively) downward self-reducible -/

namespace SAT

/-- Substitute `v := val` into a single clause: drop the clause if `(v, val)` occurs in it, and
otherwise delete all occurrences of `v`. -/
@[expose] def substClause (v : ℕ) (val : Bool) (c : Clause ℕ) : Option (Clause ℕ) :=
  if c.any fun l => decide (l.1 = v ∧ l.2 = val) then none
  else some (c.filter fun l => decide (l.1 ≠ v))

/-- Substitute `v := val` into a CNF formula, dropping satisfied clauses and false occurrences of
`v`. -/
@[expose] def substCNF (v : ℕ) (val : Bool) (φ : CNF ℕ) : CNF ℕ :=
  φ.flatMap fun c =>
    if c.any fun l => decide (l.1 = v ∧ l.2 = val) then []
    else [c.filter fun l => decide (l.1 ≠ v)]

/-- Evaluating `substCNF v val φ` under `σ` agrees with evaluating `φ` under
`Function.update σ v val`. -/
theorem eval_substCNF (v : ℕ) (val : Bool) (φ : CNF ℕ) (σ : ℕ → Bool) :
    (substCNF v val φ).eval σ = φ.eval (Function.update σ v val) := by
  classical
  induction φ with
  | nil => rfl
  | cons c rest ih =>
    change (CNF.eval σ ((if c.any fun l => decide (l.1 = v ∧ l.2 = val) then []
        else [c.filter fun l => decide (l.1 ≠ v)]) ++ substCNF v val rest)) =
      (c.eval (Function.update σ v val) && CNF.eval (Function.update σ v val) rest)
    rw [CNF.eval_append, ih]
    by_cases hsat : (c.any fun l => decide (l.1 = v ∧ l.2 = val)) = true
    · obtain ⟨l, hl, hlv⟩ := List.any_eq_true.mp hsat
      obtain ⟨hl1, hl2⟩ := of_decide_eq_true hlv
      have hc_true : c.eval (Function.update σ v val) = true := by
        rw [Clause.eval_eq_true_iff]
        exact ⟨l, hl, by simp [hl1, hl2]⟩
      rw [ite_eq_left hsat, hc_true]
      rfl
    · have hflt : Clause.eval σ (c.filter fun l => decide (l.1 ≠ v)) =
          c.eval (Function.update σ v val) := by
        rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
        constructor
        · rintro ⟨l, hl, hleval⟩
          obtain ⟨hlc, hne⟩ := List.mem_filter.mp hl
          have hne' : l.1 ≠ v := of_decide_eq_true hne
          exact ⟨l, hlc, by simpa [Literal.eval, Function.update, hne'] using hleval⟩
        · rintro ⟨l, hlc, hleval⟩
          have hne : l.1 ≠ v := fun heq => by
            have hval : l.2 = val := by
              simpa [Literal.eval, Function.update, heq] using hleval.symm
            exact hsat (List.any_eq_true.mpr ⟨l, hlc, decide_eq_true ⟨heq, hval⟩⟩)
          exact ⟨l, List.mem_filter.mpr ⟨hlc, decide_eq_true hne⟩,
            by simpa [Literal.eval, Function.update, hne] using hleval⟩
      rw [ite_eq_right hsat, CNF.eval_cons, CNF.eval_nil, Bool.and_true, hflt]

private theorem length_encList_filter_lt {α : Type} (encA : α ↪ List Bool) (p : α → Bool)
    {l : List α} {a : α} (ha : a ∈ l) (hpa : p a = false) :
    (encList encA (l.filter p)).length < (encList encA l).length := by
  induction l with
  | nil => exact nomatch ha
  | cons b xs ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp only [hpa, Bool.false_eq_true, ↓reduceIte]
      have := ComputableInDegree.length_encList_filter_le encA p xs
      enc_len [encList_cons]
    · have hlt := ih hmem
      split_ifs <;> enc_len [encList_cons]

private theorem length_encCNF_substCNF_le (v : ℕ) (val : Bool) (φ : CNF ℕ) :
    (encCNF (substCNF v val φ)).length ≤ (encCNF φ).length := by
  induction φ with
  | nil => rfl
  | cons c rest ih =>
    simp only [substCNF, List.flatMap_cons]
    split_ifs
    · change (encCNF (substCNF v val rest)).length ≤ (encCNF (c :: rest)).length
      enc_len [encCNF, encList_cons] at ih ⊢
    · change (encCNF ((c.filter fun l => decide (l.1 ≠ v)) :: substCNF v val rest)).length ≤
        (encCNF (c :: rest)).length
      have hflt := ComputableInDegree.length_encList_filter_le (encProd encNat encBool)
        (fun l : Literal ℕ => decide (l.1 ≠ v)) c
      enc_len [encCNF, encList_cons] at ih ⊢

/-- Substituting any variable that actually occurs in `φ` strictly decreases `(encCNF φ).length`. -/
theorem length_encCNF_substCNF_lt {v : ℕ} (val : Bool) {φ : CNF ℕ} (hv : v ∈ φ.vars) :
    (encCNF (substCNF v val φ)).length < (encCNF φ).length := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
  obtain ⟨c, hc, hlc⟩ := List.mem_flatten.mp hl
  induction φ with
  | nil => exact nomatch hc
  | cons c₀ rest ih =>
    simp only [substCNF, List.flatMap_cons]
    rcases List.mem_cons.mp hc with hcc | hrest
    · subst hcc
      split_ifs
      · change (encCNF (substCNF l.1 val rest)).length < (encCNF (c :: rest)).length
        have hle := length_encCNF_substCNF_le l.1 val rest
        enc_len [encCNF, encList_cons] at hle ⊢
      · change (encCNF ((c.filter fun x => decide (x.1 ≠ l.1)) ::
            substCNF l.1 val rest)).length < (encCNF (c :: rest)).length
        have hflt := length_encList_filter_lt (encProd encNat encBool)
          (fun x : Literal ℕ => decide (x.1 ≠ l.1)) hlc (by simp)
        have hle := length_encCNF_substCNF_le l.1 val rest
        enc_len [encCNF, encList_cons] at hle ⊢
    · have hlt : (encCNF (substCNF l.1 val rest)).length < (encCNF rest).length :=
        ih (List.mem_flatten.mpr ⟨c, hrest, hlc⟩)
          (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hrest, hlc⟩, rfl⟩) hrest
      split_ifs
      · change (encCNF (substCNF l.1 val rest)).length < (encCNF (c₀ :: rest)).length
        enc_len [encCNF, encList_cons] at hlt ⊢
      · change (encCNF ((c₀.filter fun x => decide (x.1 ≠ l.1)) ::
            substCNF l.1 val rest)).length < (encCNF (c₀ :: rest)).length
        have hflt := ComputableInDegree.length_encList_filter_le (encProd encNat encBool)
          (fun x : Literal ℕ => decide (x.1 ≠ l.1)) c₀
        enc_len [encCNF, encList_cons] at hlt ⊢

/-- **`SAT` is disjunctively downward self-reducible**: variable-free formulas are decided
directly, and any formula with a variable `v` is satisfiable iff `substCNF v true φ` or
`substCNF v false φ` is satisfiable, both having strictly shorter `encCNF` encodings. -/
theorem disjunctiveDownwardSelfReducible : DisjunctiveDownwardSelfReducible encCNF SAT := by
  let r (φ : CNF ℕ) : ℕ := if φ.vars.isEmpty then 0 else 2
  let q (p : CNF ℕ × ℕ) : CNF ℕ := substCNF (p.1.vars.headD 0) (p.2 == 0) p.1
  let base (φ : CNF ℕ) : Bool := φ.isEmpty
  have hr : ComputableInPolyTime r encCNF encUnary := by
    have _ := computableInPolyTime_vars
    polytime [r]
  have hbase : ComputableInPolyTime base encCNF encBool := by
    polytime [base, encCNF]
  have hq : ComputableInPolyTime q (encProd encCNF encUnary) encCNF := by
    have _ := computableInPolyTime_vars
    polytime [q, substCNF, encCNF]
  refine ⟨r, q, base, ⟨hr, hq, hbase⟩, fun φ i hi => ?_, fun φ => ?_⟩
  · have hne : φ.vars ≠ [] := fun hem => by simp [r, hem] at hi
    have hv : φ.vars.headD 0 ∈ φ.vars := by
      cases hvs : φ.vars with
      | nil => exact absurd hvs hne
      | cons v _ => simp
    exact length_encCNF_substCNF_lt (i == 0) hv
  · by_cases hvars : φ.vars.isEmpty = true
    · have hem : φ.vars = [] := List.isEmpty_iff.mp hvars
      have hclauses : ∀ c ∈ φ, c = [] := fun c hc => by
        cases c with
        | nil => rfl
        | cons l ls =>
          have : l.1 ∈ φ.vars := List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨l :: ls, hc,
            List.mem_cons_self⟩, rfl⟩
          simp [hem] at this
      simp only [r, hvars, ↓reduceIte, base]
      cases φ with
      | nil => simp [mem_SAT, CNF.Satisfiable]
      | cons c rest =>
        rw [hclauses c List.mem_cons_self]
        simp [mem_SAT, CNF.Satisfiable]
    · simp only [r, hvars, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_zero]
      constructor
      · rintro ⟨σ, hσ⟩
        let v := φ.vars.headD 0
        have hupd : Function.update σ v (σ v) = σ := Function.update_eq_self v σ
        cases hval : σ v
        · exact ⟨1, by omega, σ, by
            change (substCNF v false φ).eval σ = true
            rw [eval_substCNF, show Function.update σ v false = σ from hval ▸ hupd]
            exact hσ⟩
        · exact ⟨0, by omega, σ, by
            change (substCNF v true φ).eval σ = true
            rw [eval_substCNF, show Function.update σ v true = σ from hval ▸ hupd]
            exact hσ⟩
      · rintro ⟨i, _, σ, hσ⟩
        rw [show q (φ, i) = substCNF (φ.vars.headD 0) (i == 0) φ from rfl,
          eval_substCNF] at hσ
        exact ⟨Function.update σ (φ.vars.headD 0) (i == 0), hσ⟩

/-- **`SAT` is downward self-reducible.** -/
theorem downwardSelfReducible : DownwardSelfReducible encCNF SAT :=
  disjunctiveDownwardSelfReducible.downwardSelfReducible

end SAT

end Cslib.Complexity
