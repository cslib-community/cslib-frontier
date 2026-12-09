/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.ValidTriple
public import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Set.Finite.List

/-!
# Theorem 58 of Egidy, Glaßer and Pleyer, from Lemma 64

Egidy, Glaßer and Pleyer [EgidyGlasserPleyer2026, Theorem 58] construct an oracle `O` relative to
which Proposition Q′ holds and Proposition Q fails: the total search problem `S′^O` lies in `TFNP′`
relative to `O` (`TFNP` with polylogarithmically short solutions) but is not solvable in
polynomial time relative to `O`. The construction builds `O` as the limit of a sequence of safe
triples, and each step uses the paper's key lemma, Lemma 64, to diagonalize against the next
transducer. Lemma 64 is not proved here: this module states it as the proposition `Lemma64` and
proves everything else of Theorem 58 from it. So the theorems below are steps of Theorem 58, not
that theorem; it is tracked in [#13274](https://github.com/cslib-community/cslib-frontier/issues/13274).

## The construction

Starting from the safe triple `(0^7, ∅, ∅)` of Claim 31, step `n` handles the index `i = n + 1`
(the source indexes machines from `1`): Lemma 64 extends the triple to a safe one with
`Δ(i)` defined; if adding `i ↦ ‖w′‖` to `ϱ` keeps it safe, the step does so, and otherwise
Claim 39 gives a valid extension relative to whose extensions `N_i` rejects some input. Each step
then extends the oracle to all words of length at most `i` (Claim 32 and safety), so the oracles
exhaust `Σ*`. The choices are made by `Classical.choose`; the source's quasi-lexicographically
least choice does not matter for the result. The oracle `O` (`limitOracle`) consists of the words
some oracle of the sequence answers *yes*; every oracle of the sequence is extended by `O`
(`extends_ofSet_limitOracle`). The proofs of Claims 62 and 82 use the triple of the step that
handles the index in question, as the source's proofs do, so the limits of `ϱ` and `Δ` are not
needed.

## Main definitions

* `Cslib.Complexity.EgidyGlasserPleyer.Lemma64`: the statement of [EgidyGlasserPleyer2026,
  Lemma 64].
* `Cslib.Complexity.EgidyGlasserPleyer.triples`: the sequence of safe triples.
* `Cslib.Complexity.EgidyGlasserPleyer.limitOracle`: the oracle `O`.

## Main results

All of them assume `Lemma64`.

* `exists_mem_searchSpace_limitOracle`: every search space meets `O`, so `S^O` and `S′^O` are
  total and in `TFNP` relative to `O` (Claims 59–61, with `searchProblem_mem_TFNPWithOracle` and
  `prefixSearchProblem_mem_TFNPWithOracle`).
* `searchProblem_not_mem_FPSearchWithOracle`, `prefixSearchProblem_not_mem_FPSearchWithOracle`:
  Claim 62.
* `not_propositionQ_limitOracle`: Claim 81. `propositionQ'_limitOracle`: Claims 63 and 82.
* `exists_oracle_propositionQ'_not_propositionQ_of_lemma64`: Theorem 58, from Lemma 64.

## References

* [F. Egidy, C. Glaßer, L. Pleyer, *Relativization Barrier for the Q versus Q′ Question*,
  arXiv:2612.11447v1][EgidyGlasserPleyer2026]
-/

public section

namespace Cslib.Complexity.EgidyGlasserPleyer

open OracleComp PartialOracle Turing.MultiTapeTM ComputableInPolyTime

/-- The statement of **Lemma 64** [EgidyGlasserPleyer2026]: for every safe triple `(w, ϱ, Δ)` and
every index `j ∈ ℕ⁺ \ dom Δ`, some `w′ ⊒ w` and `d ∈ D` make `(w′, ϱ, Δ ∪ {j ↦ d})` safe. The
source's `j ∉ dom Δ` ranges over `ℕ⁺`, the domain of its `Δ`; here it is the hypothesis `1 ≤ j`.
This module does not prove it. -/
@[expose] def Lemma64 : Prop :=
  ∀ t : Triple, t.Safe → ∀ j, 1 ≤ j → ¬ (t.delta j).Dom →
    ∃ (w' : PartialOracle) (d : ℕ), t.oracle.Extends w' ∧ d ∈ searchLengths ∧
      ({ t with oracle := w', delta := Function.update t.delta j (Part.some d) } : Triple).Safe

/-! ### The construction -/

/-- The invariant of the triple after `n` steps: it is safe, its oracle is defined on `Σ≤n`, and
`Δ` and `ϱ` are defined only at indices at most `n`. -/
private structure Invariant (n : ℕ) (t : Triple) : Prop where
  safe : t.Safe
  mem_dom : ∀ v : List Bool, v.length ≤ n → v ∈ t.oracle.dom
  delta_le : ∀ i, (t.delta i).Dom → i ≤ n
  rho_le : ∀ i, (t.rho i).Dom → i ≤ n

/-- What step `n` achieves for the index `i = n + 1`: `Δ(i)` is defined, and either `ϱ(i)` is
defined or `N_i` rejects some input relative to every extension of the oracle. -/
private def StepSpec (n : ℕ) (t t' : Triple) : Prop :=
  Invariant (n + 1) t' ∧ t ≤ t' ∧ (t'.delta (n + 1)).Dom ∧ ((t'.rho (n + 1)).Dom ∨
    ∃ u, code (n + 1) u ∈ t'.oracle.dom ∧
      ∀ w'' : PartialOracle, t'.oracle.Extends w'' → acceptingPaths w''.toSet (n + 1) u = ∅)

private theorem le_stage (n : ℕ) : n ≤ stage n :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le)

private theorem le_update_of_not_dom {f : ℕ → Part ℕ} {j : ℕ} (hj : ¬ (f j).Dom) (r : ℕ) :
    f ≤ Function.update f j (Part.some r) :=
  le_update_iff.2 ⟨by rw [Part.eq_none_iff'.2 hj]; exact bot_le, fun _ _ => le_rfl⟩

private theorem dom_update_iff {f : ℕ → Part ℕ} {j i r : ℕ} :
    (Function.update f j (Part.some r) i).Dom ↔ i = j ∨ (f i).Dom := by
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- A safe triple extends, keeping `ϱ` and `Δ`, to one whose oracle is defined on `Σ≤n`. -/
private theorem Triple.Safe.exists_mem_dom {t : Triple} (ht : t.Safe) (n : ℕ) :
    ∃ w' : PartialOracle, ({ t with oracle := w' } : Triple).Safe ∧
      t ≤ { t with oracle := w' } ∧ ∀ v : List Bool, v.length ≤ n → v ∈ w'.dom := by
  obtain ⟨m, hdom⟩ := ht.dom_eq
  obtain ⟨w', hv, hle, hdom'⟩ := ht.exists_le_dom_eq hdom (le_max_left m n)
  refine ⟨w', ht.of_le hv hle, hle, fun v hv => ?_⟩
  rw [hdom']
  exact hv.trans ((le_max_right m n).trans (le_stage _))

/-- **One step of the construction** [EgidyGlasserPleyer2026, p. 15]: Lemma 64, then either
`ϱ ∪ {i ↦ ‖w′‖}` or Claim 39, then an extension of the oracle to `Σ≤i`. -/
private theorem exists_stepSpec (h64 : Lemma64) {n : ℕ} {t : Triple} (ht : Invariant n t) :
    ∃ t', StepSpec n t t' := by
  obtain ⟨w₁, d, hext₁, -, hs₁⟩ := h64 t ht.safe (n + 1) (by omega)
    fun h => by have := ht.delta_le _ h; omega
  set t₁ : Triple := { t with oracle := w₁, delta := Function.update t.delta (n + 1) (Part.some d) }
  have hρ : ¬ (t.rho (n + 1)).Dom := fun h => by have := ht.rho_le _ h; omega
  have hle₁ : t ≤ t₁ := ⟨hext₁, le_rfl, le_update_of_not_dom (fun h => by
    have := ht.delta_le _ h; omega) d⟩
  -- The triple `t₂` after the choice of `ϱ`.
  obtain ⟨t₂, hs₂, hle₂, hδ₂, hρ₂, hgoal⟩ : ∃ t₂ : Triple, t₂.Safe ∧ t₁ ≤ t₂ ∧
      t₂.delta = t₁.delta ∧ (∀ i, (t₂.rho i).Dom → i = n + 1 ∨ (t.rho i).Dom) ∧
      ((t₂.rho (n + 1)).Dom ∨ ∃ u, code (n + 1) u ∈ t₂.oracle.dom ∧
        ∀ w'' : PartialOracle, t₂.oracle.Extends w'' → acceptingPaths w''.toSet (n + 1) u = ∅) := by
    by_cases hs : ({ t₁ with
        rho := Function.update t₁.rho (n + 1) (Part.some (domLength t₁.oracle)) } : Triple).Safe
    · exact ⟨_, hs, ⟨.refl _, le_update_of_not_dom hρ _, le_rfl⟩, rfl,
        fun i => dom_update_iff.1, Or.inl (dom_update_iff.2 (Or.inl rfl))⟩
    · obtain ⟨w₂, hv₂, hle, u, hu, hempty⟩ := hs₁.exists_acceptingPaths_eq_empty (by omega) hρ hs
      exact ⟨_, hs₁.of_le hv₂ hle, hle, rfl, fun i h => Or.inr h, Or.inr ⟨u, hu, hempty⟩⟩
  obtain ⟨w₃, hs₃, hle₃, hdom₃⟩ := hs₂.exists_mem_dom (n + 1)
  refine ⟨{ t₂ with oracle := w₃ }, ⟨hs₃, hdom₃, fun i hi => ?_, fun i hi => ?_⟩,
    hle₁.trans (hle₂.trans hle₃), ?_, ?_⟩
  · rcases dom_update_iff.1 (show (t₁.delta i).Dom by rwa [← hδ₂]) with rfl | h
    · exact le_rfl
    · exact (ht.delta_le i h).trans (Nat.le_succ n)
  · rcases hρ₂ i hi with rfl | h
    · exact le_rfl
    · exact (ht.rho_le i h).trans (Nat.le_succ n)
  · exact show (t₂.delta (n + 1)).Dom by rw [hδ₂]; exact dom_update_iff.2 (Or.inl rfl)
  · rcases hgoal with h | ⟨u, hu, hempty⟩
    · exact Or.inl h
    · exact Or.inr ⟨u, hle₃.1.dom_subset hu, fun w'' hext => hempty w'' (hle₃.1.trans hext)⟩

open Classical in
/-- Step `n` of the construction, by choice; it is only applied to triples satisfying the
invariant. -/
private noncomputable def nextTriple (h64 : Lemma64) (n : ℕ) (t : Triple) : Triple :=
  if ht : Invariant n t then Classical.choose (exists_stepSpec h64 ht) else t

/-- The sequence of safe triples `(w_{n+1}, ϱ_{n+1}, Δ_{n+1})` of [EgidyGlasserPleyer2026, p. 15],
indexed from `0`: it starts with `(0^7, ∅, ∅)`, and step `n` diagonalizes against `F_{n+1}` and
handles `N_{n+1}`. -/
noncomputable def triples (h64 : Lemma64) : ℕ → Triple
  | 0 => initialTriple
  | n + 1 => nextTriple h64 n (triples h64 n)

private theorem invariant_triples_and (h64 : Lemma64) (n : ℕ) :
    Invariant n (triples h64 n) ∧ StepSpec n (triples h64 n) (triples h64 (n + 1)) := by
  induction n with
  | zero =>
    have h0 : Invariant 0 (triples h64 0) := ⟨safe_initialTriple, fun v hv => by
      simp [triples, initialTriple, initialOracle, show v.length ≤ stage 0 by omega],
      fun _ h => (Part.not_none_dom h).elim, fun _ h => (Part.not_none_dom h).elim⟩
    refine ⟨h0, ?_⟩
    change StepSpec 0 _ (nextTriple h64 0 (triples h64 0))
    simp only [nextTriple, h0, ↓reduceDIte]
    exact Classical.choose_spec (exists_stepSpec h64 h0)
  | succ n ih =>
    refine ⟨ih.2.1, ?_⟩
    change StepSpec (n + 1) _ (nextTriple h64 (n + 1) (triples h64 (n + 1)))
    simp only [nextTriple, ih.2.1, ↓reduceDIte]
    exact Classical.choose_spec (exists_stepSpec h64 ih.2.1)

private theorem invariant_triples (h64 : Lemma64) (n : ℕ) : Invariant n (triples h64 n) :=
  (invariant_triples_and h64 n).1

/-- The triples grow along the sequence. -/
theorem monotone_triples (h64 : Lemma64) : Monotone (triples h64) :=
  monotone_nat_of_le_succ fun n => (invariant_triples_and h64 n).2.2.1

/-- Every triple of the sequence is safe. -/
theorem safe_triples (h64 : Lemma64) (n : ℕ) : (triples h64 n).Safe :=
  (invariant_triples h64 n).safe

/-- The step handling index `i ≥ 1` defines `Δ(i)` or makes `N_i` reject some input relative to
every extension. -/
private theorem stepSpec_of_pos (h64 : Lemma64) {i : ℕ} (hi : 1 ≤ i) :
    ((triples h64 i).delta i).Dom ∧ (((triples h64 i).rho i).Dom ∨
      ∃ u, code i u ∈ (triples h64 i).oracle.dom ∧ ∀ w'' : PartialOracle,
        (triples h64 i).oracle.Extends w'' → acceptingPaths w''.toSet i u = ∅) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  exact (invariant_triples_and h64 n).2.2.2

/-! ### The oracle -/

/-- The oracle `O = lim w_i` of [EgidyGlasserPleyer2026, Theorem 58]: the words that some oracle
of the sequence answers *yes*. -/
def limitOracle (h64 : Lemma64) : Set (List Bool) :=
  {v | ∃ n, (triples h64 n).oracle v = some true}

/-- `O` extends every oracle of the sequence: answers never change, and every word is answered
by some oracle of the sequence (the `n`-th one is defined on `Σ≤n`). -/
theorem extends_ofSet_limitOracle (h64 : Lemma64) (n : ℕ) :
    (triples h64 n).oracle.Extends (ofSet (limitOracle h64)) := by
  intro v b hb
  simp only [ofSet, Option.some.injEq]
  cases b
  · rw [decide_eq_false_iff_not]
    rintro ⟨m, hm⟩
    rcases le_total n m with h | h
    · have := (monotone_triples h64 h).1 hb; simp [hm] at this
    · have := (monotone_triples h64 h).1 hm; simp [hb] at this
  · simp only [decide_eq_true_eq]
    exact ⟨n, hb⟩

/-- **Claim 59** [EgidyGlasserPleyer2026]: every search space `S_d`, `d ∈ D`, contains a word of
`O`, by V4 for the `d`-th triple. -/
theorem exists_mem_searchSpace_limitOracle (h64 : Lemma64) :
    ∀ d ∈ searchLengths, ∃ u ∈ searchSpace d, u ∈ limitOracle h64 := by
  intro d hd
  have ht := invariant_triples h64 d
  obtain ⟨i, hdom, hlen⟩ := ht.safe.toValid.domLength_eq
  have hmem := ht.mem_dom (List.replicate d false) (by simp)
  rw [hdom] at hmem
  simp only [Set.mem_ofPred_eq, List.length_replicate] at hmem
  obtain ⟨u, hu, huO⟩ := ht.safe.exists_mem_searchSpace d hd (by omega)
  exact ⟨u, hu, d, huO⟩

/-- **Claims 59 and 60** [EgidyGlasserPleyer2026]: `S^O ∈ TFNP^O`. -/
theorem searchProblem_mem_TFNPWithOracle_limitOracle (h64 : Lemma64) :
    searchProblem (limitOracle h64) ∈ TFNPWithOracle (limitOracle h64) encBits :=
  searchProblem_mem_TFNPWithOracle fun d hd => by
    obtain ⟨u, hu, huO⟩ := exists_mem_searchSpace_limitOracle h64 d hd
    exact ⟨u, length_eq_of_mem_searchSpace hu, huO⟩

/-! ### Claim 62 -/

/-- No function computable in polynomial time relative to `O` solves `S^O`: it would be `F_i^O`
for some `i ≥ 1`, and V5 for `Δ_{i+1}(i)` makes `F_i^O(0^{Δ(i)})` a word outside `O`. -/
private theorem not_forall_searchProblem (h64 : Lemma64) {f : List Bool → List Bool}
    (hf : ComputableInPolyTimeWithOracle (limitOracle h64) f encBits encBits) :
    ¬ ∀ x, searchProblem (limitOracle h64) x (f x) := by
  intro hsolve
  have hlen : ∀ x, (f x).length = x.length := fun x => by
    rcases hsolve x with ⟨-, h, -⟩ | ⟨-, h⟩
    · exact h
    · simp [h]
  obtain ⟨i, hi, hFi⟩ := exists_interpret_transducer_eq hf 1
  have hv := (safe_triples h64 i).toValid
  obtain ⟨n, hn⟩ := Part.dom_iff_mem.1 (stepSpec_of_pos h64 hi).1
  obtain ⟨hdef, hno⟩ := hv.diagonalizes hn
  have hext := extends_ofSet_limitOracle h64 i
  have heq := (hdef.interpret_eq_of_extends hext).1
  rw [toSet_ofSet] at heq
  have hno' := hext hno
  rcases hsolve (List.replicate n false) with ⟨-, -, hmem⟩ | ⟨hnD, -⟩
  · rw [← hFi _ (hlen _), heq] at hmem
    simp [ofSet, hmem] at hno'
  · exact hnD (by simpa using (hv.delta_mem hn).2)

/-- **Claim 62** [EgidyGlasserPleyer2026], for `S^O`: `S^O ∉ FP^O`. -/
theorem searchProblem_not_mem_FPSearchWithOracle (h64 : Lemma64) :
    searchProblem (limitOracle h64) ∉ FPSearchWithOracle (limitOracle h64) encBits := fun hmem =>
  have hS := searchProblem_mem_TFNPWithOracle_limitOracle h64
  let ⟨_, hf, hfR⟩ := (mem_FPSearchWithOracle_iff_polyTimeSelectable hS.1 hS.2).1 hmem
  not_forall_searchProblem h64 hf hfR

/-- **Claim 62** [EgidyGlasserPleyer2026], for `S′^O`: `S′^O ∉ FP^O`, since padding a solution of
`S′^O` with zeros gives one of `S^O`. -/
theorem prefixSearchProblem_not_mem_FPSearchWithOracle (h64 : Lemma64) :
    prefixSearchProblem (limitOracle h64) ∉ FPSearchWithOracle (limitOracle h64) encBits := by
  intro hmem
  have hS := prefixSearchProblem_mem_TFNPWithOracle (exists_mem_searchSpace_limitOracle h64)
  obtain ⟨f, hf, hfR⟩ := (mem_FPSearchWithOracle_iff_polyTimeSelectable hS.1 hS.2).1 hmem
  refine not_forall_searchProblem h64
    (f := fun x => f x ++ List.replicate (x.length - solutionLength x.length) false) (hf.map_with
    (g := fun x y => y ++ List.replicate (x.length - solutionLength x.length) false) ?_) hfR
  polytime [solutionLength]

/-- **Claim 81** [EgidyGlasserPleyer2026]: Q fails relative to `O`. The source derives it from
`S′^O`; `S^O` serves as well. -/
theorem not_propositionQ_limitOracle (h64 : Lemma64) : ¬ PropositionQ (limitOracle h64) :=
  fun hQ => searchProblem_not_mem_FPSearchWithOracle h64
    (propositionQ_iff_TFNP_subset_FPSearch.1 hQ (searchProblem_mem_TFNPWithOracle_limitOracle h64))

/-! ### Claims 63 and 82 -/

open Classical in
/-- **Claims 63 and 82** [EgidyGlasserPleyer2026]: if `N_j^O` accepts every input, then `ϱ(j) = r`
is defined, and for every `x` with `|code(j, x)| ≥ r` the answer of `O` at `code(j, x)` is the
first bit of an accepting path of `N_j^O(x)`. -/
private theorem exists_decide_mem_firstBits (h64 : Lemma64) {j : ℕ} (hj : 1 ≤ j)
    (htot : ∀ x, (acceptingPaths (limitOracle h64) j x).Nonempty) : ∃ r : ℕ, ∀ x,
      r ≤ (code j x).length →
        decide (code j x ∈ limitOracle h64) ∈ firstBits (limitOracle h64) j x := by
  -- Claim 63: otherwise the step handling `j` made `N_j` reject an input relative to `O`.
  have hρ : ((triples h64 j).rho j).Dom := by
    refine (stepSpec_of_pos h64 hj).2.resolve_right fun ⟨u, _, hempty⟩ => ?_
    have := hempty _ (extends_ofSet_limitOracle h64 j)
    rw [toSet_ofSet] at this
    exact (htot u).ne_empty this
  refine ⟨((triples h64 j).rho j).get hρ, fun x hx => ?_⟩
  set n := max j (code j x).length
  have hle := monotone_triples h64 (le_max_left j (code j x).length)
  have hv := (safe_triples h64 n).toValid
  have hdom := (invariant_triples h64 n).mem_dom (code j x) (le_max_right _ _)
  have hR : code j x ∈ requiredCodewords (triples h64 n).rho :=
    ⟨j, x, _, rfl, hle.2.1 j _ (Part.get_mem _), hx⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hdom
  have hext := extends_ofSet_limitOracle h64 n
  have hbO : decide (code j x ∈ limitOracle h64) = b := by simpa [ofSet] using hext hb
  have hα := hv.acceptingPaths_eq_of_extends hdom hext
  rw [toSet_ofSet] at hα
  rw [hbO, firstBits, hα]
  exact hv.encodesAt _ hR j x rfl b hb

/-- **Claim 82** [EgidyGlasserPleyer2026]: Q′ holds relative to `O`. By the characterization of
Q′ through total `NPbV` functions, take a total single-bit relation `R` whose graph is in `NP^O`;
its bits with their certificates are the accepting paths of some `N_j^O`, `j ≥ 1`. Claim 63 and
`EncodesAt` make the answer of `O` at `code(j, x)` a value of `R` at `x` once `|x| ≥ ϱ(j)`, and a
finite table answers the shorter inputs. -/
theorem propositionQ'_limitOracle (h64 : Lemma64) : PropositionQ' (limitOracle h64) := by
  classical
  set O := limitOracle h64
  refine propositionQ'_iff_NPbV.2 fun R ⟨⟨_, p, V, hV, hpV⟩, hbit⟩ htot => ?_
  -- The machine `N_j`: a path `b :: z` checks the certificate `z` for `(x, [b])`.
  obtain ⟨j, hj, hα⟩ := exists_acceptingPaths_eq (A := O)
    (V := fun xy => V ((xy.1, [xy.2.headD false]), xy.2.tail))
    (c := 1 + p.comp (2 * Polynomial.X + 2))
    (hV.preprocess (by fun_prop)) (fun n => by simp) 1
  have hpath : ∀ x b z, b :: z ∈ acceptingPaths O j x ↔
      z.length = p.eval (2 * x.length + 2) ∧ V ((x, [b]), z) = true := fun x b z => by
    rw [hα]
    simp only [verifierSearch, Set.mem_ofPred_eq, Encoding.encBits, Function.Embedding.coeFn_mk,
      id_eq, List.length_cons, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_comp,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, List.headD_cons,
      List.tail_cons]
    exact and_congr_left fun _ => by omega
  have hR : ∀ x b, R x [b] ↔ ∃ z, b :: z ∈ acceptingPaths O j x := fun x b => by
    simp only [hpath]
    refine (hpV (x, [b])).trans ?_
    simp [show 2 * x.length + 1 + 1 = 2 * x.length + 2 by omega]
  have hbits : ∀ x, ∃ b, R x [b] := fun x => by
    obtain ⟨w, hw⟩ := htot x
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 (hbit x w hw)
    exact ⟨b, hw⟩
  choose bit hbitR using hbits
  obtain ⟨r, hr⟩ := exists_decide_mem_firstBits h64 hj fun x =>
    let ⟨z, hz⟩ := (hR x _).1 (hbitR x); ⟨_, hz⟩
  -- The table for the inputs shorter than `r`.
  set T := ((List.finite_length_lt Bool r).subset (show {x : List Bool | x.length < r ∧
    bit x = true} ⊆ {x | x.length < r} from fun _ hx => hx.1)).toFinset.toList
  refine ⟨fun x => [if x.length < r then decide (x ∈ T) else decide (code j x ∈ O)], ?_,
    fun x => ?_⟩
  · exact ((computableInPolyTimeWithOracle_mem O).preprocess (computableInPolyTime_code j)).map_with
      (output := encBits) (g := fun x b => [if x.length < r then decide (x ∈ T) else b])
      (by polytime)
  · by_cases hx : x.length < r
    · have hT : decide (x ∈ T) = bit x := by simp [T, hx]
      simp only [hx, ↓reduceIte, hT]
      exact hbitR x
    · simp only [hx, ↓reduceIte]
      have hlen : x.length ≤ timeBound j x.length :=
        (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
      obtain ⟨y, hy, hhead⟩ := hr x (by have := timeBound_lt_length_code j x; omega)
      obtain ⟨z, rfl⟩ : ∃ z, y = decide (code j x ∈ O) :: z := by
        cases y with
        | nil => simp at hhead
        | cons b z => exact ⟨z, by simpa using hhead⟩
      exact (hR x _).2 ⟨z, hy⟩

/-! ### Theorem 58 -/

/-- **Theorem 58 of [EgidyGlasserPleyer2026], from Lemma 64.** This is not the cited theorem: it
assumes the paper's Lemma 64 (`Lemma64`), which is not proved here. Under it there is an oracle
`O` relative to which Q′ holds, Q fails, and the total search problem `S′^O` is in `TFNP′`
relative to `O` (in `TFNP` with solutions of length `l(|x|)`, polylogarithmic in `|x|`) but not in
`FP` relative to `O`. -/
theorem exists_oracle_propositionQ'_not_propositionQ_of_lemma64 (h64 : Lemma64) :
    ∃ O : Set (List Bool), PropositionQ' O ∧ ¬ PropositionQ O ∧
      prefixSearchProblem O ∈ TFNPWithOracle O encBits ∧
      (∀ x w, prefixSearchProblem O x w → w.length = solutionLength x.length) ∧
      prefixSearchProblem O ∉ FPSearchWithOracle O encBits :=
  ⟨limitOracle h64, propositionQ'_limitOracle h64, not_propositionQ_limitOracle h64,
    prefixSearchProblem_mem_TFNPWithOracle (exists_mem_searchSpace_limitOracle h64),
    fun _ _ => length_eq_of_prefixSearchProblem,
    prefixSearchProblem_not_mem_FPSearchWithOracle h64⟩

end Cslib.Complexity.EgidyGlasserPleyer
