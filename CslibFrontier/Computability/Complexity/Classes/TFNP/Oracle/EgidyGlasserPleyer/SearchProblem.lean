/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Data.Set.Card

/-!
# The search problems of Egidy, Glaßer and Pleyer

Egidy, Glaßer and Pleyer [EgidyGlasserPleyer2026] construct an oracle `O` relative to which every
total `NP` search problem allows the first bit of a solution to be computed in polynomial time,
while some total search problem cannot be solved in polynomial time. The search problem that
witnesses the second half looks for a word of `O` of the input's length, at the sparse lengths
`D = {2 ^ 2 ^ i + 1}`; the oracle construction keeps a word of `O` in every *search space* `S_d`,
the words of length `d ∈ D` that are zero after their first `l(d) = min(d, ⌈log₂ d⌉²)` bits.

This module formalizes the stage arithmetic, the search spaces and the two search problems `S^O`
and `S′^O` of [EgidyGlasserPleyer2026], and proves the first property the paper needs of them:
relative to every oracle that meets every search space, both are total search problems in `TFNP`
relative to `O`, and the solutions of `S′^O` have length `l(|x|)`, polylogarithmic in `|x|`. These
are steps of [EgidyGlasserPleyer2026, Theorem 58], not that theorem: the oracle construction
(validity, Lemma 64 and the diagonalization) is not formalized here, so neither `Q′` relative to
`O` nor `S^O ∉ FP^O` is claimed. Theorem 58 is tracked in
[#12774](https://github.com/cslib-community/cslib-frontier/issues/12774).

The source's numbered items map to this module as follows.

* Definition 7: `stage` (`s_i = 2 ^ 2 ^ i`), `stages` (`S`) and `searchLengths`
  (`D = {s_i + 1}`).
* Claim 8: `stage_succ` (S1), `stage_add_one_lt_stage_succ` (S2) and
  `disjoint_stages_searchLengths` (S3). Claim 9, `k ≤ 2 ^ k`, follows from core's
  `Nat.lt_two_pow_self`.
* Claim 11 is used in the proofs of Claims 60 and 61 only to decide whether `|x| ∈ D`. That test
  is `computableInPolyTime_decide_mem_searchLengths`, a multi-tape Turing machine theorem on unary
  input. It checks `m = 2 ^ ⌊log₂ m⌋` and `⌊log₂ m⌋ = 2 ^ ⌊log₂ ⌊log₂ m⌋⌋` for `m = n - 1`
  instead of iterating squaring; the source's linear-time bound is not formalized.
* Definition 19: `solutionLength` (`l`) and `searchSpace` (`S_d`). The logarithm is `Nat.clog 2`,
  the binary logarithm rounded up as in the source's `⌈log n⌉`; `Nat.clog 2 0 = 0`, so
  `l 0 = 0`.
* Observation 20: `three_le_ncard_searchSpace`.
* §3, Construction: `searchProblem` (`S^O`) and `prefixSearchProblem` (`S′^O`).
* Claims 59 and 60: `searchProblem_mem_TFNPWithOracle`.
* Claims 59 and 61: `prefixSearchProblem_mem_TFNPWithOracle` and
  `length_eq_of_prefixSearchProblem`. The source's `TFNP′` is `TFNP` with solutions of
  polylogarithmic length; the two theorems state its two parts.

The source's hypothesis on `O` is condition V4 of its valid triples, in the limit: every search
space contains a word of `O`. The theorem on `S′^O` takes it as the hypothesis
`∀ d ∈ searchLengths, ∃ u ∈ searchSpace d, u ∈ O`. The theorem on `S^O` needs only the weaker
hypothesis that `O` has a word of every length in `D`, since `S^O` does not mention the search
spaces; `length_eq_of_mem_searchSpace` derives it from V4.

## Main definitions

* `Cslib.Complexity.EgidyGlasserPleyer.stage`, `.stages`, `.searchLengths`: the stages
  `s_i = 2 ^ 2 ^ i`, the set `S` and the set `D = {s_i + 1}`.
* `Cslib.Complexity.EgidyGlasserPleyer.solutionLength`: `l(n) = min(n, ⌈log₂ n⌉²)`.
* `Cslib.Complexity.EgidyGlasserPleyer.searchSpace`: the search space `S_d`.
* `Cslib.Complexity.EgidyGlasserPleyer.searchProblem`, `.prefixSearchProblem`: the search
  problems `S^O` and `S′^O`.

## Main results

* `Cslib.Complexity.EgidyGlasserPleyer.stage_succ`, `.stage_add_one_lt_stage_succ`,
  `.disjoint_stages_searchLengths`: Claim 8.
* `Cslib.Complexity.EgidyGlasserPleyer.computableInPolyTime_decide_mem_searchLengths`: membership
  in `D` is decidable in polynomial time on unary input.
* `Cslib.Complexity.EgidyGlasserPleyer.three_le_ncard_searchSpace`: Observation 20.
* `Cslib.Complexity.EgidyGlasserPleyer.searchProblem_mem_TFNPWithOracle`: `S^O ∈ TFNP^O` for
  every oracle with a word of every length in `D` (Claims 59 and 60).
* `Cslib.Complexity.EgidyGlasserPleyer.prefixSearchProblem_mem_TFNPWithOracle`,
  `.length_eq_of_prefixSearchProblem`: `S′^O ∈ TFNP^O` with solutions of length `l(|x|)` (Claims 59
  and 61).

## References

* [F. Egidy, C. Glaßer, L. Pleyer, *Relativization Barrier for the Q versus Q′ Question*,
  arXiv:2612.11447v1][EgidyGlasserPleyer2026]
-/

public section

namespace Cslib.Complexity.EgidyGlasserPleyer

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Stages -/

/-- The stage `s_i = 2 ^ 2 ^ i` [EgidyGlasserPleyer2026, Definition 7]. -/
@[expose] def stage (i : ℕ) : ℕ := 2 ^ 2 ^ i

/-- The set `S = {s_i | i ∈ ℕ}` of stages [EgidyGlasserPleyer2026, Definition 7]. -/
@[expose] def stages : Set ℕ := Set.range stage

/-- The set `D = {s_i + 1 | i ∈ ℕ}` of lengths at which the search problems search the oracle
[EgidyGlasserPleyer2026, Definition 7]. -/
@[expose] def searchLengths : Set ℕ := Set.range fun i => stage i + 1

/-- **Claim 8, S1** [EgidyGlasserPleyer2026]: `s_i ^ 2 = s_{i+1}`. -/
theorem stage_succ (i : ℕ) : stage (i + 1) = stage i ^ 2 := by
  rw [stage, stage, pow_succ, pow_mul]

/-- **Claim 8, S2** [EgidyGlasserPleyer2026]: `d_i = s_i + 1 < s_{i+1}`. -/
theorem stage_add_one_lt_stage_succ (i : ℕ) : stage i + 1 < stage (i + 1) := by
  have : 2 ≤ stage i := Nat.le_self_pow (Nat.two_pow_pos i).ne' 2
  rw [stage_succ, sq]
  nlinarith

private theorem even_stage (i : ℕ) : Even (stage i) :=
  (Nat.even_pow' (Nat.two_pow_pos i).ne').2 even_two

/-- **Claim 8, S3** [EgidyGlasserPleyer2026]: `S` and `D` are disjoint, since stages are even. -/
theorem disjoint_stages_searchLengths : Disjoint stages searchLengths := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have hj : stage j + 1 = stage i := hj
  have := (even_stage j).add_one
  rw [hj] at this
  exact Nat.not_even_iff_odd.2 this (even_stage i)

/-- A natural number is a stage exactly when it is a power of two whose exponent is a power of
two. -/
private theorem mem_stages_iff {m : ℕ} :
    m ∈ stages ↔ m = 2 ^ Nat.log 2 m ∧ Nat.log 2 m = 2 ^ Nat.log 2 (Nat.log 2 m) := by
  constructor
  · rintro ⟨i, rfl⟩
    simp only [stage, Nat.log_pow one_lt_two, and_self]
  · rintro ⟨hm, hlog⟩
    exact ⟨Nat.log 2 (Nat.log 2 m), by rw [stage, ← hlog, ← hm]⟩

/-- `n ∈ D` exactly when `m = n - 1` is a power of two whose exponent is a power of two: `m` is
`2 ^ ⌊log₂ m⌋` and `⌊log₂ m⌋` is `2 ^ ⌊log₂ ⌊log₂ m⌋⌋`. This decides membership in `D`: the
`DecidablePred` instance below uses it, and since an instance body is exposed, it is public. -/
theorem mem_searchLengths_iff {n : ℕ} : n ∈ searchLengths ↔
    n - 1 = 2 ^ Nat.log 2 (n - 1) ∧ Nat.log 2 (n - 1) = 2 ^ Nat.log 2 (Nat.log 2 (n - 1)) := by
  rw [← mem_stages_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have : 0 < stage i := Nat.two_pow_pos _
    change stage i + 1 = n
    omega

instance : DecidablePred (· ∈ searchLengths) := fun _ =>
  decidable_of_iff' _ mem_searchLengths_iff

/-- **Membership in `D` is decidable in polynomial time** on unary input, so whether the length of
an input word lies in `D` is decidable in polynomial time. This is the use that
[EgidyGlasserPleyer2026] makes of Claim 11 in Claims 60 and 61; the machine checks
that `m = n - 1` satisfies `m = 2 ^ ⌊log₂ m⌋` and `⌊log₂ m⌋ = 2 ^ ⌊log₂ ⌊log₂ m⌋⌋` instead of
iterating squaring. -/
theorem computableInPolyTime_decide_mem_searchLengths :
    ComputableInPolyTime (fun n => decide (n ∈ searchLengths)) encUnary encBool := by
  have hm : ComputableInPolyTime (fun n : ℕ => n - 1) encUnary encUnary := by fun_prop
  have hlog := unary_log_two.comp hm
  have h := bool_and' (decide_eq' (unary_to_binary.comp hm) (binary_two_pow.comp hlog))
    (decide_eq' (unary_to_binary.comp hlog) (binary_two_pow.comp (unary_log_two.comp hlog)))
  have heq : (fun n => decide (n ∈ searchLengths)) = fun n : ℕ =>
      decide (n - 1 = 2 ^ Nat.log 2 (n - 1)) &&
        decide (Nat.log 2 (n - 1) = 2 ^ Nat.log 2 (Nat.log 2 (n - 1))) := by
    funext n
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
      decide_eq_true_iff, mem_searchLengths_iff]
  rw [heq]
  exact h

/-! ### Search spaces -/

/-- The length `l(n) = min(n, ⌈log₂ n⌉²)` of the free part of a search space
[EgidyGlasserPleyer2026, Definition 19]. The logarithm is `Nat.clog 2`, rounded up as in the
source, with `Nat.clog 2 0 = 0`. -/
@[expose] def solutionLength (n : ℕ) : ℕ := min n (Nat.clog 2 n ^ 2)

/-- `l(n) ≤ n`, so the free part of a search space fits in its words. -/
theorem solutionLength_le (n : ℕ) : solutionLength n ≤ n := min_le_left _ _

/-- The search space `S_d = {u 0^(d - l(d)) | |u| = l(d)}` of words of length `d` that are zero
after their first `l(d)` bits [EgidyGlasserPleyer2026, Definition 19]. -/
@[expose] def searchSpace (d : ℕ) : Set (List Bool) :=
  {w | ∃ u : List Bool, u.length = solutionLength d ∧
    w = u ++ List.replicate (d - solutionLength d) false}

/-- The words of a search space `S_d` have length `d`. -/
theorem length_eq_of_mem_searchSpace {d : ℕ} {w : List Bool} (hw : w ∈ searchSpace d) :
    w.length = d := by
  obtain ⟨u, hu, rfl⟩ := hw
  simp only [List.length_append, List.length_replicate, hu]
  exact Nat.add_sub_cancel' (solutionLength_le d)

private theorem two_le_solutionLength {d : ℕ} (hd : 3 ≤ d) : 2 ≤ solutionLength d := by
  have : 1 < Nat.clog 2 d := (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega)
  exact le_min (by omega) (by nlinarith)

/-- **Observation 20** [EgidyGlasserPleyer2026]: every search space has at least three words. -/
theorem three_le_ncard_searchSpace {d : ℕ} (hd : d ∈ searchLengths) :
    3 ≤ (searchSpace d).ncard := by
  obtain ⟨i, rfl⟩ := hd
  set d := stage i + 1
  have hd : 3 ≤ d := by
    have : 2 ≤ stage i := Nat.le_self_pow (Nat.two_pow_pos i).ne' 2
    omega
  obtain ⟨k, hk⟩ : ∃ k, solutionLength d = k + 2 :=
    ⟨solutionLength d - 2, by have := two_le_solutionLength hd; omega⟩
  have hfin : (searchSpace d).Finite :=
    (List.finite_length_eq Bool d).subset fun _ => length_eq_of_mem_searchSpace
  have hmem (a b : Bool) : a :: b :: List.replicate k false ++
      List.replicate (d - solutionLength d) false ∈ searchSpace d :=
    ⟨_, by simp [hk], rfl⟩
  refine (Set.two_lt_ncard_iff hfin).2 ⟨_, _, _, hmem false false, hmem true false,
    hmem false true, ?_, ?_, ?_⟩ <;> simp

/-! ### The search problems -/

/-- The search problem `S^O` of [EgidyGlasserPleyer2026, §3]: an instance `x` whose length lies in
`D` has as solutions the words of `O` of length `|x|`; any other instance has the single solution
`0^|x|`. -/
@[expose] def searchProblem (O : Set (List Bool)) (x w : List Bool) : Prop :=
  x.length ∈ searchLengths ∧ w.length = x.length ∧ w ∈ O ∨
    x.length ∉ searchLengths ∧ w = List.replicate x.length false

/-- The search problem `S′^O` of [EgidyGlasserPleyer2026, §3]: the solutions at `x` are the words
`v` such that `v 0^(|x| - l(|x|))` is a solution of `S^O` at `x`. -/
@[expose] def prefixSearchProblem (O : Set (List Bool)) (x w : List Bool) : Prop :=
  searchProblem O x (w ++ List.replicate (x.length - solutionLength x.length) false)

/-- **The solutions of `S′^O` at `x` have length `l(|x|)`** [EgidyGlasserPleyer2026, Claim 61]:
polylogarithmic in `|x|`, as the source's class `TFNP′` requires. -/
theorem length_eq_of_prefixSearchProblem {O : Set (List Bool)} {x w : List Bool}
    (h : prefixSearchProblem O x w) : w.length = solutionLength x.length := by
  have hle := solutionLength_le x.length
  have : w.length + (x.length - solutionLength x.length) = x.length := by
    rcases h with ⟨-, h, -⟩ | ⟨-, h⟩
    · simpa only [List.length_append, List.length_replicate] using h
    · simpa only [List.length_append, List.length_replicate] using congrArg List.length h
  omega

/-- Claim 59 [EgidyGlasserPleyer2026] for `S′^O`: a word of `O` in the search space of length
`|x|` gives a solution, and otherwise `0^l(|x|)` is one. -/
private theorem isTotalSearch_prefixSearchProblem {O : Set (List Bool)}
    (hO : ∀ d ∈ searchLengths, ∃ u ∈ searchSpace d, u ∈ O) :
    IsTotalSearch (prefixSearchProblem O) := by
  intro x
  by_cases hx : x.length ∈ searchLengths
  · obtain ⟨_, hw, hu⟩ := hO _ hx
    obtain ⟨v, -, rfl⟩ := id hw
    exact ⟨v, Or.inl ⟨hx, length_eq_of_mem_searchSpace hw, hu⟩⟩
  · refine ⟨List.replicate (solutionLength x.length) false, Or.inr ⟨hx, ?_⟩⟩
    rw [← List.replicate_add, Nat.add_sub_cancel' (solutionLength_le _)]

/-- Claim 60 [EgidyGlasserPleyer2026] without totality: `S^O` is polynomially balanced, and a
polynomial-time test of `|x| ∈ D` followed by one oracle query decides it. -/
private theorem searchProblem_mem_FNPWithOracle (O : Set (List Bool)) :
    searchProblem O ∈ FNPWithOracle O encBits := by
  classical
  refine ⟨⟨Polynomial.X, fun x w h => ?_⟩, fun p => if decide (p.1.length ∈ searchLengths) then
      decide (p.2.length = p.1.length) && decide (p.2 ∈ O)
      else decide (p.2 = List.replicate p.1.length false), ?_, fun x w => ?_⟩
  · rw [Polynomial.eval_X]
    rcases h with ⟨-, h, -⟩ | ⟨-, rfl⟩
    · exact h.le
    · simp
  · have hD : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × Bool => decide (q.1.1.length ∈ searchLengths))
        (encProd (encProd encBits encBits) encBool) encBool :=
      computableInPolyTime_decide_mem_searchLengths.comp (by fun_prop)
    exact ((computableInPolyTimeWithOracle_mem O).preprocess (snd encBits encBits)).map_with
      (g := fun p b => if decide (p.1.length ∈ searchLengths) then
        decide (p.2.length = p.1.length) && b
        else decide (p.2 = List.replicate p.1.length false)) (by fun_prop)
  · unfold searchProblem
    by_cases hx : x.length ∈ searchLengths <;> simp [hx]

/-- **`S^O` is a total search problem in `TFNP` relative to `O`** for every oracle `O` that has a
word of every length in `D` [EgidyGlasserPleyer2026, Claims 59 and 60]; an oracle that meets every
search space has one, by `length_eq_of_mem_searchSpace`. This is a step of
[EgidyGlasserPleyer2026, Theorem 58], whose oracle construction is not formalized here and is
tracked in [#12774](https://github.com/cslib-community/cslib-frontier/issues/12774). -/
theorem searchProblem_mem_TFNPWithOracle {O : Set (List Bool)}
    (hO : ∀ d ∈ searchLengths, ∃ u : List Bool, u.length = d ∧ u ∈ O) :
    searchProblem O ∈ TFNPWithOracle O encBits := by
  refine ⟨searchProblem_mem_FNPWithOracle O, fun x => ?_⟩
  by_cases hx : x.length ∈ searchLengths
  · obtain ⟨u, hu, huO⟩ := hO _ hx
    exact ⟨u, Or.inl ⟨hx, hu, huO⟩⟩
  · exact ⟨_, Or.inr ⟨hx, rfl⟩⟩

/-- **`S′^O` is a total search problem in `TFNP` relative to `O`** for every oracle `O` that meets
every search space [EgidyGlasserPleyer2026, Claims 59 and 61]. With
`length_eq_of_prefixSearchProblem`, its solutions are polylogarithmically short, so `S′^O` is in the
source's class `TFNP′` relative to `O`. This is a step of [EgidyGlasserPleyer2026, Theorem 58],
whose oracle construction is not formalized here and is tracked in
[#12774](https://github.com/cslib-community/cslib-frontier/issues/12774). -/
theorem prefixSearchProblem_mem_TFNPWithOracle {O : Set (List Bool)}
    (hO : ∀ d ∈ searchLengths, ∃ u ∈ searchSpace d, u ∈ O) :
    prefixSearchProblem O ∈ TFNPWithOracle O encBits := by
  obtain ⟨-, V, hV, hRV⟩ := searchProblem_mem_FNPWithOracle O
  refine ⟨⟨⟨Polynomial.X, fun x w h => ?_⟩, fun p => V (p.1, p.2 ++
      List.replicate (p.1.length - solutionLength p.1.length) false), hV.preprocess ?_,
      fun x w => hRV x _⟩, isTotalSearch_prefixSearchProblem hO⟩
  · rw [length_eq_of_prefixSearchProblem h, Polynomial.eval_X]
    exact solutionLength_le x.length
  · have hl : ComputableInPolyTime (fun n => solutionLength n) encUnary encUnary := by
      unfold solutionLength
      fun_prop
    have hl' : ComputableInPolyTime (fun p : List Bool × List Bool => solutionLength p.1.length)
        (encProd encBits encBits) encUnary := hl.comp (by fun_prop)
    fun_prop

end Cslib.Complexity.EgidyGlasserPleyer
