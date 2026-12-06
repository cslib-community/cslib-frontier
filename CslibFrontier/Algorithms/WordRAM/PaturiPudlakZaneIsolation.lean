/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.BitString.Hamming
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.NumberTheory.Harmonic.Bounds
public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.SetCover.Greedy
public import CslibFrontier.Algorithms.WordRAM.PPZ.Round
public import CslibFrontier.Computability.Complexity.FineGrained.PPZ
public import CslibFrontier.Computability.Complexity.FineGrained.Schoening
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Logics.Propositional.CNF.Coding
public import Mathlib.InformationTheory.Coding.PrefixFree

/-!
# Deterministic PPZ Prefix-Free Coding, Seed Decoding, and Covering-Code Local-Search Bounds

This module builds deterministic coding, Word-RAM execution, and Hamming-ball search infrastructure
on top of the Satisfiability Coding Lemma (`Cslib.Logic.PL.CNF.forced`,
`Cslib.Logic.PL.CNF.sum_two_pow_card_forced_le`,
`Cslib.Logic.PL.CNF.sum_two_rpow_card_isolated_div_le`, and
`Cslib.Logic.PL.CNF.card_isolatedInputs_mul_two_rpow_le` in
`CslibFrontier.Logics.Propositional.CNF.Coding`, using `Cslib.BitString.isolatedInputs`) and the
probabilistic PPZ analysis (`Cslib.Complexity.PPZ.roundWith_apply_eq`,
`Cslib.Complexity.PPZ.round_apply_ge`, and `Cslib.Complexity.PPZ.round_success_of_satisfiable` in
`CslibFrontier.Computability.Complexity.FineGrained.PPZ`) [Paturi, Pudlák, and Zane][PPZ1997;
PaturiPudlakZane1999]:

1. **Prefix-free variable-length PPZ coding** (`ppzCodeword`, `ppzStreamDecode`): bridges the
   clause-forcing predicate `Cslib.Logic.PL.CNF.forced` with the operational unit-clause oracle
   `Cslib.Complexity.PPZ.forced` (`mem_forced_symm_iff`, `card_forced_symm_add_unforcedCount`),
   proves exact stream recovery (`ppzStreamDecode_append`) and prefix-freeness
   (`isPrefixFree_ppzCodeword`), and derives the Kraft inequality
   (`kraft_sum_two_pow_neg_unforced_le_one`) as the variable-length counterpart of
   `Cslib.Logic.PL.CNF.sum_two_pow_card_forced_le`.
2. **Deterministic `n`-bit seed decoding and single-permutation cover** (`ppzSeedDecode`): proves
   that each satisfying assignment `σ` has fiber size `2 ^ |φ.forced π.symm σ|`
   (`card_seed_fiber_eq`), and combines `Cslib.Complexity.PPZ.round_success_of_satisfiable` with
   distance-1 isolation to extract a single permutation `π` under which at least `2^{n / k}` seeds
   decode to satisfying assignments (`exists_perm_seed_cover_general_ksat`).
3. **Zero-`rand` Word-RAM seed-decoder round** (`detSeedRoundCode`, `detSeedRoundCode_spec`):
   executes `ppzSeedDecode` and clause verification deterministically
   (`detSeedRoundCode.IsRandFree`) on `Cslib.WordRAM` within `n * (28 * E + 35) + 12 * E + 15`
   instructions while preserving the stored permutation array.
4. **Global greedy Hamming covering code and combinatorial `(2 - 2/(k+1))^n` leaf bound**
   (`detBallSearch`, `detBallLeaves`, `greedyCoveringCode`, `coveringCodeKSAT`): instantiates
   `Cslib.Algorithms.Lean.SetCover.greedy` over `ℚ` [Chvátal][Chvatal1979; WilliamsonShmoys2011] to
   cover `{0, 1}^n` with at most `H(ballSize n r) · 2^n / ballSize n r ≤ (1 + n ln 2) · 2^n /
   ballSize n r` Hamming balls, and bounds the post-construction `k`-ary ball-search tree leaf count
   `coveringCodeKSATLeaves` by `3 (n + 1) (1 + n ln 2) (2 - 2 / (k + 1))^n`
   (`coveringCodeKSAT_leaves_le`, combinatorial step after [Dantsin et al.][DantsinEtAl2002]).

## Scope and limitations of `greedyCoveringCode` and `coveringCodeKSAT`

* `greedyCoveringCode` runs greedy set cover globally over all `2^n` points and candidate centers in
  `{0, 1}^n`, performing `> 2^{2n}` construction work (slower than brute-force search) rather than
  the block-partitioned covering-code construction of [Dantsin et al.][DantsinEtAl2002].
* `coveringCodeKSAT_leaves_le` certifies **only** the post-construction combinatorial search-tree
  leaf count `coveringCodeKSATLeaves`, **not** a `Cslib.WordRAM` or multi-tape Turing machine total
  running time.
* Block-partitioned `Cslib.WordRAM` covering-code construction and end-to-end sub-`2^n`
  deterministic runtime certification remain an open follow-up gap.
* All bounds are classical `(2 - Θ(1/k))^n` / `2^{(1 - 1/k) n}` exponential bounds consistent with
  `Cslib.Complexity.WeakETH` and Non-Uniform ETH (uniform ETH on multi-tape Turing machines and
  logarithmic-word RAMs is refuted [MITHardnessGroup2026SH]).

## Main definitions

* `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.ppzCodeword`,
  `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.ppzStreamDecode`: deterministic PPZ
  variable-length encoder and prefix-stream decoder.
* `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.ppzSeedDecode`: deterministic `n`-bit seed
  decoder for PPZ under a fixed variable order.
* `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.detSeedRoundCode`: zero-`rand` deterministic
  `Cslib.WordRAM` program executing `ppzSeedDecode` and verifying clause satisfaction.
* `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.detBallSearch`,
  `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.detBallLeaves`: deterministic depth-`r`
  Hamming-ball search and its inspected search-tree leaf count.
* `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.greedyCoveringCode`,
  `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.coveringCodeKSAT`,
  `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.coveringCodeKSATLeaves`: global
  `Cslib.Algorithms.Lean.SetCover.greedy` Hamming covering code (`> 2^{2n}` global construction
  work, unpartitioned) and the resulting combinatorial ball-search procedure and leaf count.

## Main results

* `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.ppzStreamDecode_append`,
  `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.isPrefixFree_ppzCodeword`,
  `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.kraft_sum_two_pow_neg_unforced_le_one`:
  exact stream decoding, prefix-freeness of PPZ codewords on satisfying assignments, and the
  resulting Kraft inequality bridging to `Cslib.Logic.PL.CNF.sum_two_pow_card_forced_le`.
* `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.card_seed_fiber_eq`,
  `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.exists_perm_seed_cover_general_ksat`:
  exact `2 ^ |φ.forced π.symm σ|` seed fiber size and existence of a single permutation covering at
  least `2^{n / k}` satisfying seeds via distance-1 isolation.
* `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.detSeedRoundCode_spec`: deterministic
  `Cslib.WordRAM.ExecWithin` specification of `detSeedRoundCode`.
* `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.length_greedyCoveringCode_le_harmonic`,
  `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.length_greedyCoveringCode_le`: harmonic and
  `(1 + n ln 2) · 2^n / ballSize n r` size bounds on `greedyCoveringCode`.
* `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.coveringCodeKSAT_complete_iff`,
  `Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.coveringCodeKSAT_leaves_le`: decision/witness
  completeness and post-construction `3 (n + 1) (1 + n ln 2) (2 - 2/(k+1))^n` search-tree leaf
  bound (combinatorial leaf count only, not a machine runtime bound; global code construction costs
  `> 2^{2n}`).

## References

* [V. Chvátal, *A greedy heuristic for the set-covering problem*][Chvatal1979]
* [E. Dantsin, A. Goerdt, E. A. Hirsch, R. Kannan, J. Kleinberg, C. Papadimitriou, P. Raghavan,
  U. Schöning, *A deterministic (2 - 2/(k+1))^n algorithm for k-SAT based on local
  search*][DantsinEtAl2002] (locator not verified from a local PDF copy)
* [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH]
* [R. Paturi, P. Pudlák, F. Zane, *Satisfiability Coding Lemma*][PPZ1997]
* [R. Paturi, P. Pudlák, F. Zane, *Satisfiability Coding Lemma*][PaturiPudlakZane1999]
* [D. P. Williamson and D. B. Shmoys, *The Design of Approximation
  Algorithms*][WilliamsonShmoys2011]
-/

public section

namespace Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation

open Cslib.Logic.PL Cslib.Complexity.PPZ Cslib.BitString Finset
open Cslib.WordRAM Cslib.WordRAM.Block
open Cslib.Algorithms.WordRAM.Schoening (encodeClauses assignmentAt)
open Cslib.Algorithms.WordRAM.PPZ (optCode PartialAt forcedCode forcedCode_spec
  RoundFrame roundCheck roundCheck_exec)
open Cslib.Algorithms.WordRAM.PPZ.Reg

variable {n : ℕ}

/-! ### Section 1: Bridge to `CNF.forced` and Prefix-Free PPZ Bit-Stream Coding -/

/-- Along any satisfying assignment `σ`, a variable `x` belongs to the canonical forced set
`φ.forced π.symm σ` (`CslibFrontier.Logics.Propositional.CNF.Coding`) if and only if the operational
unit-clause oracle `Cslib.Complexity.PPZ.forced` assigns `x` when its predecessors in `π` follow
`σ`. -/
theorem mem_forced_symm_iff {φ : CNF (Fin n)} {σ : Fin n → Bool} (hσ : φ.eval σ = true)
    (π : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ φ.forced π.symm σ ↔ forced φ (restrict σ (prefixSet π (π.symm x))) x ≠ none := by
  rw [CNF.mem_forced]
  constructor
  · rintro ⟨c, hc, hmem, hrest⟩
    have hunit : IsUnitOn (restrict σ (prefixSet π (π.symm x))) x (σ x) c := by
      refine ⟨⟨(x, σ x), hmem, rfl, rfl⟩, fun ⟨u, b⟩ hl => ?_⟩
      split_ifs with hux
      · subst hux
        exact by_contra fun hb => lt_irrefl (π.symm u) (hrest (u, b) hl (by simp [hb])).1
      · obtain ⟨hlt, hne⟩ := hrest (u, b) hl fun h => hux (congrArg Prod.fst h)
        simp [Cslib.Complexity.PPZ.restrict, mem_prefixSet, hlt, Bool.eq_not_iff.mpr hne]
    unfold Cslib.Complexity.PPZ.forced
    split_ifs with h1 h2 <;> try exact Option.some_ne_none _
    cases hσx : σ x <;> rw [hσx] at hunit
    exacts [absurd ⟨c, hc, hunit⟩ h2, absurd ⟨c, hc, hunit⟩ h1]
  · intro hne
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
    obtain rfl : b = σ x := (forced_eq hσ (fun _ _ => eq_of_restrict_eq_some) hb).symm
    have hex : ∃ c ∈ φ, IsUnitOn (restrict σ (prefixSet π (π.symm x))) x (σ x) c := by
      unfold Cslib.Complexity.PPZ.forced at hb
      split_ifs at hb with h1 h2
      · exact (Option.some.inj hb) ▸ h1
      · exact (Option.some.inj hb) ▸ h2
    obtain ⟨c, hc, ⟨⟨u₀, b₀⟩, hl₀, hu₀, hb₀⟩, hall⟩ := hex
    dsimp only at hu₀ hb₀
    subst hu₀
    subst hb₀
    refine ⟨c, hc, hl₀, fun ⟨u, b⟩ hl hne_l => ?_⟩
    have hu := hall (u, b) hl
    dsimp only at hu
    by_cases hux : u = u₀
    · subst hux
      simp only [↓reduceIte] at hu
      exact (hne_l (Prod.ext rfl hu)).elim
    · simp only [hux, ↓reduceIte, Cslib.Complexity.PPZ.restrict] at hu
      split_ifs at hu with hmem
      · rw [Option.some.injEq, Bool.eq_not_iff] at hu
        exact ⟨mem_prefixSet.mp hmem, hu⟩

/-- Along any satisfying assignment `σ`, the canonical forced variables `φ.forced π.symm σ` and the
PPZ unforced steps `unforcedCount φ σ π n` partition the `n` variables. -/
@[simp] theorem card_forced_symm_add_unforcedCount {φ : CNF (Fin n)} {σ : Fin n → Bool}
    (hσ : φ.eval σ = true) (π : Equiv.Perm (Fin n)) :
    (φ.forced π.symm σ).card + unforcedCount φ σ π n = n := by
  classical
  rw [unforcedCount, unforcedCountWith_eq_card]
  have hfeq : φ.forced π.symm σ =
      univ.filter fun x : Fin n => forced φ (restrict σ (prefixSet π (π.symm x))) x ≠ none :=
    Finset.ext fun x => by simp [mem_forced_symm_iff hσ π x, -CNF.mem_forced]
  rw [hfeq, add_comm]
  exact (card_filter_add_card_filter_not
    (fun x : Fin n => forced φ (restrict σ (prefixSet π (π.symm x))) x = none)).trans
    (by rw [card_univ, Fintype.card_fin])

/-- Prefix of the deterministic PPZ codeword over the first `i` steps of `π`, recording `σ (π j)`
only when `π j` is not forced by any unit clause under `restrict σ (prefixSet π j)`. -/
private def ppzCodewordPrefix (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n))
    (σ : Fin n → Bool) : ℕ → List Bool
  | 0 => []
  | i + 1 =>
    if h : i < n then
      ppzCodewordPrefix φ π σ i ++
        if forced φ (restrict σ (prefixSet π i)) (π ⟨i, h⟩) = none then [σ (π ⟨i, h⟩)] else []
    else ppzCodewordPrefix φ π σ i

/-- **PPZ variable-length codeword** (after [Paturi, Pudlák, and Zane,
Lemma 1][PaturiPudlakZane1999]) of assignment `σ` under variable order `π`, recording `σ (π i)` at
the unforced steps `i < n`. -/
def ppzCodeword (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) (σ : Fin n → Bool) : List Bool :=
  ppzCodewordPrefix φ π σ n

private theorem length_ppzCodewordPrefix (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n))
    (σ : Fin n → Bool) (i : ℕ) :
    (ppzCodewordPrefix φ π σ i).length = unforcedCount φ σ π i := by
  induction i with
  | zero => simp [ppzCodewordPrefix, unforcedCount, unforcedCountWith]
  | succ i ih =>
    by_cases h : i < n
    · simp only [ppzCodewordPrefix, h, ↓reduceDIte, List.length_append, ih, unforcedCount,
        unforcedCountWith_succ _ _ π h]
      split_ifs <;> simp
    · have hcnt : unforcedCount φ σ π (i + 1) = unforcedCount φ σ π i := by
        unfold unforcedCount unforcedCountWith
        exact congrArg card (filter_congr fun _ _ => and_congr_left fun _ => by omega)
      simp [ppzCodewordPrefix, h, ih, hcnt]

/-- The length of the PPZ codeword of `σ` under `π` is `unforcedCount φ σ π n`. -/
@[simp] theorem length_ppzCodeword (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n))
    (σ : Fin n → Bool) :
    (ppzCodeword φ π σ).length = unforcedCount φ σ π n :=
  length_ppzCodewordPrefix φ π σ n

/-- One step of the deterministic PPZ bit-stream decoder. -/
private def ppzStreamStep (φ : CNF (Fin n)) (τ : Fin n → Option Bool) (x : Fin n)
    (stream : List Bool) : Option ((Fin n → Option Bool) × List Bool) :=
  match forced φ τ x with
  | some b => some (Function.update τ x (some b), stream)
  | none =>
    match stream with
    | [] => none
    | b :: rest => some (Function.update τ x (some b), rest)

/-- First `i` steps of the deterministic PPZ stream decoder in order `π`. -/
private def ppzStreamRun (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) :
    ℕ → List Bool → Option ((Fin n → Option Bool) × List Bool)
  | 0, stream => some (fun _ => none, stream)
  | i + 1, stream =>
    if h : i < n then
      match ppzStreamRun φ π i stream with
      | none => none
      | some p => ppzStreamStep φ p.1 (π ⟨i, h⟩) p.2
    else ppzStreamRun φ π i stream

/-- Deterministic PPZ stream decoder returning the decoded total assignment paired with the
unconsumed suffix of `stream`. -/
def ppzStreamDecode (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n))
    (stream : List Bool) : Option ((Fin n → Bool) × List Bool) :=
  (ppzStreamRun φ π n stream).map fun p => (fun x => p.1 x == some true, p.2)

private theorem ppzStreamRun_append {φ : CNF (Fin n)} {σ : Fin n → Bool} (hσ : φ.eval σ = true)
    (π : Equiv.Perm (Fin n)) (i : ℕ) (tail : List Bool) :
    ppzStreamRun φ π i (ppzCodewordPrefix φ π σ i ++ tail) =
      some (restrict σ (prefixSet π i), tail) := by
  induction i generalizing tail with
  | zero =>
    simp [ppzStreamRun, ppzCodewordPrefix, prefixSet_zero, Cslib.Complexity.PPZ.restrict,
      funext_iff]
  | succ i ih =>
    by_cases h : i < n
    · simp only [ppzCodewordPrefix, h, ↓reduceDIte, List.append_assoc]
      simp only [ppzStreamRun, h, ↓reduceDIte, ih, ppzStreamStep]
      set τ := Cslib.Complexity.PPZ.restrict σ (prefixSet π i)
      set x := π ⟨i, h⟩
      cases hf : forced φ τ x with
      | none => simp [τ, x, prefixSet_succ π h, restrict_insert]
      | some b =>
        have hb : σ x = b := forced_eq hσ (fun _ _ => eq_of_restrict_eq_some) hf
        simp [← hb, τ, x, prefixSet_succ π h, restrict_insert]
    · have hpref : prefixSet π (i + 1) = prefixSet π i :=
        Finset.ext fun _ => by simp only [mem_prefixSet]; omega
      simp [ppzCodewordPrefix, ppzStreamRun, h, hpref, ih]

/-- **Exact prefix-decoding identity**: for every satisfying assignment `σ`, `ppzStreamDecode`
recovers `(σ, tail)` from `ppzCodeword φ π σ ++ tail`. -/
theorem ppzStreamDecode_append {φ : CNF (Fin n)} {σ : Fin n → Bool} (hσ : φ.eval σ = true)
    (π : Equiv.Perm (Fin n)) (tail : List Bool) :
    ppzStreamDecode φ π (ppzCodeword φ π σ ++ tail) = some (σ, tail) := by
  unfold ppzStreamDecode ppzCodeword
  rw [ppzStreamRun_append hσ π n tail, restrict_prefixSet_self]
  simp

/-- `ppzCodeword φ π` is injective on the set of satisfying assignments of `φ`. -/
theorem ppzCodeword_injOn (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) :
    Set.InjOn (ppzCodeword φ π) {σ : Fin n → Bool | φ.eval σ = true} := by
  intro σ₁ hσ₁ σ₂ hσ₂ heq
  have h₁ := ppzStreamDecode_append hσ₁ π []
  have h₂ := ppzStreamDecode_append hσ₂ π []
  rw [List.append_nil] at h₁ h₂
  rw [heq, h₂] at h₁
  exact (Prod.mk.inj (Option.some.inj h₁)).1.symm

/-- **Satisfiability Coding Lemma (prefix-free code form)**
[Paturi, Pudlák, and Zane, Lemma 1][PaturiPudlakZane1999]: for every formula `φ` and variable order
`π`, the codewords `ppzCodeword φ π σ` of satisfying assignments `σ` form a prefix-free binary
code. -/
theorem isPrefixFree_ppzCodeword (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) :
    InformationTheory.IsPrefixFree
      ((ppzCodeword φ π) '' {σ : Fin n → Bool | φ.eval σ = true}) := by
  rintro w₁ ⟨σ₁, hσ₁, rfl⟩ w₂ ⟨σ₂, hσ₂, rfl⟩ ⟨tail, htail⟩
  have h₁ := ppzStreamDecode_append hσ₁ π tail
  have h₂ := ppzStreamDecode_append hσ₂ π []
  rw [htail] at h₁
  rw [List.append_nil] at h₂
  rw [h₂] at h₁
  rw [(Prod.mk.inj (Option.some.inj h₁)).1]

/-- **Kraft corollary for PPZ codewords**: applying Kraft's inequality directly to
`isPrefixFree_ppzCodeword` gives `∑_{φ.eval σ = true} 2^{-unforcedCount φ σ π n} ≤ 1`, which via
`card_forced_symm_add_unforcedCount` is the variable-length Kraft counterpart of
`Cslib.Logic.PL.CNF.sum_two_pow_card_forced_le` divided by `2 ^ n`. -/
theorem kraft_sum_two_pow_neg_unforced_le_one (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) :
    ∑ σ ∈ univ.filter (fun σ : Fin n → Bool => φ.eval σ = true),
      (2 : ℝ) ^ (-(unforcedCount φ σ π n : ℝ)) ≤ 1 := by
  classical
  set S := univ.filter fun σ : Fin n → Bool => φ.eval σ = true
  let C : Finset (List Bool) := S.image (ppzCodeword φ π)
  have hsub : (C : Set (List Bool)) ⊆
      (ppzCodeword φ π) '' {σ : Fin n → Bool | φ.eval σ = true} := by
    intro w hw
    rcases mem_image.mp hw with ⟨σ, hσ, rfl⟩
    exact ⟨σ, (mem_filter.mp hσ).2, rfl⟩
  have hkraft := ((isPrefixFree_ppzCodeword φ π).anti hsub).finsetSum_one_div_card_pow_length_le_one
  rw [Fintype.card_bool, Nat.cast_ofNat] at hkraft
  have hinj : Set.InjOn (ppzCodeword φ π) (S : Set (Fin n → Bool)) :=
    fun _ h₁ _ h₂ h => ppzCodeword_injOn φ π (mem_filter.mp h₁).2 (mem_filter.mp h₂).2 h
  rw [sum_image hinj] at hkraft
  refine le_trans (le_of_eq (sum_congr rfl fun σ _ => ?_)) hkraft
  rw [length_ppzCodeword, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]

/-! ### Section 2: Deterministic `n`-Bit Seed Decoder and Single-Permutation Seed Cover -/

/-- First `i` steps of the deterministic `n`-bit seed PPZ decoder: at step `j < n`, sets `π j` to
its unit-clause forced value if present, and to `seed ⟨j, h⟩` otherwise. -/
private def ppzSeedRun (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n))
    (seed : Fin n → Bool) : ℕ → (Fin n → Option Bool)
  | 0 => fun _ => none
  | i + 1 =>
    if h : i < n then
      let τ := ppzSeedRun φ π seed i
      let b := (forced φ τ (π ⟨i, h⟩)).getD (seed ⟨i, h⟩)
      Function.update τ (π ⟨i, h⟩) (some b)
    else ppzSeedRun φ π seed i

/-- Deterministic `n`-bit seed PPZ decoder mapping `seed : Fin n → Bool` to a total assignment. -/
def ppzSeedDecode (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n))
    (seed : Fin n → Bool) : Fin n → Bool :=
  fun x => ppzSeedRun φ π seed n x == some true

private theorem ppzSeedRun_eq_none_of_notMem (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n))
    (seed : Fin n → Bool) {i : ℕ} {y : Fin n} (hy : y ∉ prefixSet π i) :
    ppzSeedRun φ π seed i y = none := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hy' : y ∉ prefixSet π i := fun h => hy (by rw [mem_prefixSet] at h ⊢; omega)
    by_cases h : i < n
    · simp only [ppzSeedRun, h, ↓reduceDIte]
      have hne : y ≠ π ⟨i, h⟩ := fun e => hy (by simp [e, mem_prefixSet])
      rw [Function.update_of_ne hne]
      exact ih hy'
    · simp [ppzSeedRun, h, ih hy']

private theorem ppzSeedRun_eq_restrict_iff {φ : CNF (Fin n)} {σ : Fin n → Bool}
    (hσ : φ.eval σ = true) (π : Equiv.Perm (Fin n)) (seed : Fin n → Bool) (i : ℕ) :
    ppzSeedRun φ π seed i = restrict σ (prefixSet π i) ↔
      ∀ j : Fin n, j.val < i →
        forced φ (restrict σ (prefixSet π j.val)) (π j) = none → seed j = σ (π j) := by
  induction i with
  | zero =>
    simp [ppzSeedRun, prefixSet_zero, Cslib.Complexity.PPZ.restrict, funext_iff]
  | succ i ih =>
    by_cases h : i < n
    · set x := π ⟨i, h⟩
      have hxi : x ∉ prefixSet π i := apply_notMem_prefixSet_self π h
      constructor
      · intro heq
        have hprev : ppzSeedRun φ π seed i = Cslib.Complexity.PPZ.restrict σ (prefixSet π i) := by
          funext y
          by_cases hy : y = x
          · subst hy
            rw [ppzSeedRun_eq_none_of_notMem φ π seed hxi]
            simp [Cslib.Complexity.PPZ.restrict, hxi]
          · have hy' := congrFun heq y
            simp only [ppzSeedRun, h, ↓reduceDIte, x, Function.update_of_ne hy,
              prefixSet_succ π h, restrict_insert] at hy'
            exact hy'
        intro j hj hnone
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact (ih.mp hprev) j hj' hnone
        · have hx_eq := congrFun heq x
          have hfin : (⟨j.val, h⟩ : Fin n) = j := Fin.ext rfl
          simp only [ppzSeedRun, h, ↓reduceDIte, hprev, hfin, x, hnone, Option.getD_none,
            Function.update_self, prefixSet_succ π h, restrict_insert, Option.some.injEq] at hx_eq
          exact hx_eq
      · intro hall
        have hprev : ppzSeedRun φ π seed i = restrict σ (prefixSet π i) :=
          ih.mpr fun j hj => hall j (Nat.lt_succ_of_lt hj)
        simp only [ppzSeedRun, h, ↓reduceDIte, hprev, prefixSet_succ π h, restrict_insert]
        congr 2
        cases hf : forced φ (restrict σ (prefixSet π i)) (π ⟨i, h⟩) with
        | none => simpa using hall ⟨i, h⟩ (Nat.lt_succ_self i) hf
        | some b => exact (forced_eq hσ (fun _ _ => eq_of_restrict_eq_some) hf).symm
    · have hpref : prefixSet π (i + 1) = prefixSet π i :=
        Finset.ext fun _ => by simp only [mem_prefixSet]; omega
      simp only [ppzSeedRun, h, ↓reduceDIte, hpref, ih]
      refine forall_congr' fun j => imp_congr_left ?_
      have := j.isLt
      omega

private theorem ppzSeedRun_isSome_of_mem_prefixSet (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n))
    (seed : Fin n → Bool) (i : ℕ) {y : Fin n} (hy : y ∈ prefixSet π i) :
    ∃ b, ppzSeedRun φ π seed i y = some b := by
  induction i with
  | zero => simp [prefixSet_zero] at hy
  | succ i ih =>
    by_cases h : i < n
    · rw [prefixSet_succ π h, mem_insert] at hy
      simp only [ppzSeedRun, h, ↓reduceDIte]
      rcases hy with rfl | hy
      · exact ⟨_, Function.update_self _ _ _⟩
      · by_cases heq : y = π ⟨i, h⟩
        · subst heq; exact ⟨_, Function.update_self _ _ _⟩
        · rw [Function.update_of_ne heq]; exact ih hy
    · have hpref : prefixSet π (i + 1) = prefixSet π i :=
        Finset.ext fun _ => by simp only [mem_prefixSet]; omega
      rw [hpref] at hy
      simpa [ppzSeedRun, h] using ih hy

private theorem ppzSeedRun_self (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) (seed : Fin n → Bool)
    (x : Fin n) :
    ppzSeedRun φ π seed n x = some (ppzSeedDecode φ π seed x) := by
  obtain ⟨b, hb⟩ := ppzSeedRun_isSome_of_mem_prefixSet φ π seed n
    (by simp [prefixSet_self] : x ∈ prefixSet π n)
  simp only [ppzSeedDecode, hb]
  cases b <;> rfl

/-- `ppzSeedDecode φ π seed = σ` holds for a satisfying assignment `σ` iff `seed` agrees with
`σ ∘ π` at all unforced positions. -/
theorem ppzSeedDecode_eq_iff {φ : CNF (Fin n)} {σ : Fin n → Bool} (hσ : φ.eval σ = true)
    (π : Equiv.Perm (Fin n)) (seed : Fin n → Bool) :
    ppzSeedDecode φ π seed = σ ↔
      ∀ j : Fin n,
        forced φ (restrict σ (prefixSet π j.val)) (π j) = none → seed j = σ (π j) := by
  have hiff := ppzSeedRun_eq_restrict_iff hσ π seed n
  rw [restrict_prefixSet_self] at hiff
  constructor
  · intro hdec j hnone
    refine (hiff.mp ?_) j j.isLt hnone
    funext x
    rw [ppzSeedRun_self, hdec]
  · intro hall
    have hrun := hiff.mpr fun j _ hnone => hall j hnone
    funext x
    have hx := congrFun hrun x
    rw [ppzSeedRun_self] at hx
    exact Option.some.inj hx

/-- Exact fiber size of the deterministic seed decoder: for every satisfying assignment `σ` and
order `π`, `2 ^ (φ.forced π.symm σ).card` seeds `seed : Fin n → Bool` decode to `σ`. -/
theorem card_seed_fiber_eq {φ : CNF (Fin n)} {σ : Fin n → Bool} (hσ : φ.eval σ = true)
    (π : Equiv.Perm (Fin n)) :
    (univ.filter fun seed : Fin n → Bool => ppzSeedDecode φ π seed = σ).card =
      2 ^ (φ.forced π.symm σ).card := by
  classical
  let F : Finset (Fin n) := univ.filter fun j : Fin n =>
    forced φ (restrict σ (prefixSet π j.val)) (π j) ≠ none
  have hFcard : F.card = (φ.forced π.symm σ).card := by
    refine card_equiv π fun j => ?_
    simp only [F, mem_filter, mem_univ, true_and, mem_forced_symm_iff hσ π (π j),
      Equiv.symm_apply_apply]
  let G : Finset (Fin n → Bool) := univ.filter fun seed : Fin n → Bool =>
    ppzSeedDecode φ π seed = σ
  have hbij : Fintype.card G = Fintype.card (F → Bool) := by
    refine Fintype.card_congr
      { toFun := fun s j => s.val j.val
        invFun := fun f =>
          ⟨fun j => if hj : j ∈ F then f ⟨j, hj⟩ else σ (π j), by
            rw [mem_filter]
            refine ⟨mem_univ _, (ppzSeedDecode_eq_iff hσ π _).mpr fun j hnone => ?_⟩
            have hjF : j ∉ F := by simp [F, hnone]
            simp [hjF]⟩
        left_inv := fun s => by
          ext j
          by_cases hj : j ∈ F
          · simp [hj]
          · have hnone : forced φ (restrict σ (prefixSet π j.val)) (π j) = none :=
              by_contra fun hne => hj (mem_filter.mpr ⟨mem_univ _, hne⟩)
            have hs := (ppzSeedDecode_eq_iff hσ π s.val).mp (mem_filter.mp s.property).2 j hnone
            simp [hj, hs]
        right_inv := fun f => by ext j; simp [j.property] }
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, hFcard] at hbij
  exact hbij

/-- **Single-permutation deterministic seed-covering bound via distance-1 isolation**
(derandomizing the order choice of [Paturi, Pudlák, and Zane][PPZ1997; PaturiPudlakZane1999] from
`Cslib.Complexity.PPZ.round_success_of_satisfiable`): for every satisfiable `k`-CNF `φ` (`k ≥ 1`)
on `n` variables, there exists a single permutation `π : Equiv.Perm (Fin n)` under which at least
`2^{n / k}` deterministic `n`-bit seeds decode via `ppzSeedDecode φ π` to satisfying assignments of
`φ`. -/
theorem exists_perm_seed_cover_general_ksat {k : ℕ} (hk : 1 ≤ k) {φ : CNF (Fin n)}
    (hsat : φ.Satisfiable) (hlen : ∀ c ∈ φ, c.length ≤ k) :
    ∃ π : Equiv.Perm (Fin n),
      (2 : ℝ) ^ ((n : ℝ) / k) ≤
        ((univ.filter fun seed : Fin n → Bool =>
          φ.eval (ppzSeedDecode φ π seed) = true).card : ℝ) := by
  classical
  set S : Finset (Fin n → Bool) := univ.filter fun σ => φ.eval σ = true
  have hN : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hcard_eq : ∀ π : Equiv.Perm (Fin n),
      ((univ.filter fun seed : Fin n → Bool =>
          φ.eval (ppzSeedDecode φ π seed) = true).card : ℝ) =
        ∑ σ ∈ S, (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ unforcedCount φ σ π n := by
    intro π
    have hbiU : (univ.filter fun seed : Fin n → Bool =>
        φ.eval (ppzSeedDecode φ π seed) = true) =
        S.biUnion fun σ => univ.filter fun seed : Fin n → Bool => ppzSeedDecode φ π seed = σ := by
      ext seed
      simp [S]
    have hdisj : Set.PairwiseDisjoint (S : Set (Fin n → Bool))
        (fun σ => univ.filter fun seed : Fin n → Bool => ppzSeedDecode φ π seed = σ) :=
      fun _ _ _ _ hne => disjoint_filter.mpr fun _ _ h₁ h₂ => hne (h₁.symm.trans h₂)
    rw [hbiU, card_biUnion hdisj, Nat.cast_sum]
    refine sum_congr rfl fun σ hσ => ?_
    have hσ' : φ.eval σ = true := (mem_filter.mp hσ).2
    rw [card_seed_fiber_eq hσ' π, Nat.cast_pow, Nat.cast_ofNat]
    have hpart := card_forced_symm_add_unforcedCount hσ' π
    calc
      (2 : ℝ) ^ (φ.forced π.symm σ).card =
          (2 : ℝ) ^ (φ.forced π.symm σ).card *
            ((2 : ℝ) ^ unforcedCount φ σ π n * (1 / 2 : ℝ) ^ unforcedCount φ σ π n) := by
        rw [← mul_pow, mul_one_div_cancel (by norm_num), one_pow, mul_one]
      _ = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ unforcedCount φ σ π n := by
        rw [← mul_assoc, ← pow_add, hpart]
  set g : (Fin n → Bool) → (Fin n → Option Bool) := fun σ x => some (σ x)
  set E : Set (Fin n → Option Bool) := {τ | ∃ σ, φ.eval σ = true ∧ τ = g σ}
  have hg : Function.Injective g := fun _ _ h =>
    funext fun x => Option.some_injective _ (congrFun h x)
  have hevent_eq : ((round φ).toOuterMeasure E).toReal = ∑ σ ∈ S, ((round φ) (g σ)).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    symm
    calc
      ∑ σ ∈ S, ((round φ) (g σ)).toReal =
          ∑ σ ∈ S, if g σ ∈ E then ((round φ) (g σ)).toReal else 0 :=
        sum_congr rfl fun σ hσ => (ite_eq_left ⟨σ, (mem_filter.mp hσ).2, rfl⟩).symm
      _ = ∑ τ ∈ S.image g, if τ ∈ E then ((round φ) τ).toReal else 0 :=
        (sum_image (f := fun τ => if τ ∈ E then ((round φ) τ).toReal else 0)
          fun _ _ _ _ h => hg h).symm
      _ = ∑ τ : Fin n → Option Bool, if τ ∈ E then ((round φ) τ).toReal else 0 := by
        refine sum_subset (subset_univ _) fun τ _ hnot => ite_eq_right_iff.mpr ?_
        rintro ⟨σ, hσ, rfl⟩
        exact absurd (mem_image.mpr ⟨σ, mem_filter.mpr ⟨mem_univ _, hσ⟩, rfl⟩) hnot
      _ = _ := sum_congr rfl fun τ _ => by split_ifs <;> rfl
  have hround_sum : ∑ σ ∈ S, ((round φ) (g σ)).toReal =
      (∑ π : Equiv.Perm (Fin n),
        ((univ.filter fun seed : Fin n → Bool =>
          φ.eval (ppzSeedDecode φ π seed) = true).card : ℝ)) / ((2 : ℝ) ^ n * n.factorial) := by
    have hpt : ∀ σ ∈ S, ((round φ) (g σ)).toReal =
        ∑ π : Equiv.Perm (Fin n),
          ((n.factorial : ℝ))⁻¹ * (1 / 2 : ℝ) ^ unforcedCount φ σ π n :=
      fun σ hσ => roundWith_apply_eq (O := forced φ) fun _ hτ _ _ h =>
        forced_eq (mem_filter.mp hσ).2 hτ h
    rw [sum_congr rfl hpt, sum_comm]
    simp only [hcard_eq, ← mul_sum]
    field_simp
  have hsucc := round_success_of_satisfiable hk hsat hlen
  change (2 : ℝ) ^ (-((1 - 1 / (k : ℝ)) * n)) ≤ ((round φ).toOuterMeasure E).toReal at hsucc
  rw [hevent_eq, hround_sum, le_div_iff₀ (by positivity)] at hsucc
  have hmul : (2 : ℝ) ^ (-((1 - 1 / (k : ℝ)) * n)) * ((2 : ℝ) ^ n * n.factorial) =
      (2 : ℝ) ^ ((n : ℝ) / k) * n.factorial := by
    rw [← mul_assoc, ← Real.rpow_natCast 2 n, ← Real.rpow_add two_pos]
    congr 1; congr 1; ring
  rw [hmul] at hsucc
  by_contra hall
  push Not at hall
  have hsum_lt : ∑ π : Equiv.Perm (Fin n),
      ((univ.filter fun seed : Fin n → Bool =>
        φ.eval (ppzSeedDecode φ π seed) = true).card : ℝ) <
      ∑ _π : Equiv.Perm (Fin n), (2 : ℝ) ^ ((n : ℝ) / k) :=
    sum_lt_sum_of_nonempty univ_nonempty fun π _ => hall π
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_comm] at hsum_lt
  linarith

/-! ### Section 3: Zero-`rand` Deterministic Word-RAM Seed-Decoder Round -/

/-- Clear the `n` partial-assignment words at `tBase` to `2` (`none`), leaving the permutation
array at `pBase = tBase + n` and seed array at `tBase + 2 n` untouched. -/
private def detClearBody : Code .standard 32 := ram[
  addr ← tBase + iReg; *addr ← two; iReg ← iReg + one ]

/-- Loop clearing `τ[0 .. n - 1]` to `2`. -/
private def detClearLoop : Code .standard 32 := .loop (.lt iReg nReg) detClearBody

/-- Load `P[i]` into `xReg`. -/
private def detLoadVarCode : Code .standard 32 := ram[ addr ← pBase + iReg; xReg ← *addr ]

/-- One deterministic step of `ppzSeedDecode` on `Cslib.WordRAM`: reads `x = P[i]`, scans for a
unit clause (`forcedCode`), falls back to the stored seed bit `seed[i]` at `pBase + n + i` when
`res = 2`, writes `τ[x]`, and advances `i`. -/
private def detSeedStepCode : Code .standard 32 := ram[
  ⟪detLoadVarCode⟫; ⟪forcedCode⟫;
  if res = two then [ addr ← pBase + nReg; addr ← addr + iReg; res ← *addr ] else [ res ← res ];
  addr ← tBase + xReg; *addr ← res; iReg ← iReg + one ]

/-- Full `n`-step deterministic seed-decoding loop. -/
private def detSeedLoopCode : Code .standard 32 := .loop (.lt iReg nReg) detSeedStepCode

/-- Complete zero-`rand` Word-RAM round: initializes `τ` to unset, runs `n` deterministic
seed-decoding steps, and invokes `roundCheck` to place satisfaction (`0` or `1`) in `out`. -/
def detSeedRoundCode : Code .standard 32 := ram[
  iReg ← zero; ⟪detClearLoop⟫; iReg ← zero; ⟪detSeedLoopCode⟫; ⟪roundCheck⟫ ]

/-- `detSeedRoundCode` contains zero `rand` instructions. -/
@[simp] theorem isRandFree_detSeedRoundCode : detSeedRoundCode.IsRandFree := by decide

/-- Instruction budget for `detSeedRoundCode` on `n` variables and encoded clause length `E`. -/
@[expose] def detSeedRoundTime (n E : ℕ) : ℕ :=
  n * (28 * E + 35) + 12 * E + 15

private theorem detClearLoop_spec {φ : CNF (Fin n)} {C Tb w : ℕ} {M : ℕ → ℕ}
    (hw : Fits w (Tb + 2 * n)) (π : Equiv.Perm (Fin n)) :
    ∀ (d : ℕ) (x : Data 32), RoundFrame φ C Tb M x → x.regs iReg + d = n →
      (∀ t : Fin n, x.mem (Tb + n + t.val) = (π t).val) →
      (∀ v < x.regs iReg, x.mem (Tb + v) = 2) →
      ∃ y, ExecWithin w detClearLoop x y (5 * d + 2) ∧ RoundFrame φ C Tb M y ∧
        (∀ t : Fin n, y.mem (Tb + n + t.val) = (π t).val) ∧
        (∀ v < n, y.mem (Tb + v) = 2)
  | 0, x, hx, hd, hP, hv => by
    have hc : ¬(Cond.lt iReg nReg).Holds x := by simp [Cond.holds_lt, hx.nReg_eq]; omega
    exact ⟨x, (ExecWithin.loop_exit hc).mono (by omega), hx, hP, fun v hv' => hv v (by omega)⟩
  | d + 1, x, hx, hd, hP, hv => by
    set i := x.regs iReg with hi
    have : Fits w (Tb + i) := hw.of_le (by omega)
    have : Fits w (i + 1) := hw.of_le (by omega)
    refine WP.exists_execWithin
      (WP.loop_iter (by simp [Cond.holds_lt, hx.nReg_eq, ← hi]; omega) ?_)
    wram_exec [detClearBody, hx.tBase_eq, hx.two_eq, hx.one_eq, ← hi]
    wram_call (detClearLoop_spec hw π d _ (by struct_frame hx) (by wram_simp; omega)
      (fun t => by have := hP t; have := t.isLt; mem_frame)
      (fun v hv' => by
        wram_simp at hv'
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hv') with rfl | hvi
        · mem_frame
        · have := hv v hvi; mem_frame))
      with z ⟨hzf, hzP, hzv⟩
    exact ⟨by omega, hzf, hzP, hzv⟩

private theorem detSeedStepCode_spec {φ : CNF (Fin n)} {C Tb w : ℕ} {M : ℕ → ℕ}
    (hw : Fits w (Tb + 3 * n)) (hT : 1 ≤ Tb) (π : Equiv.Perm (Fin n)) (seed : Fin n → Bool)
    (hseed : ∀ j : Fin n, M (Tb + 2 * n + j.val) = (seed j).toNat)
    {i : ℕ} (hi : i < n) {x : Data 32} (hx : RoundFrame φ C Tb M x) (hiReg : x.regs iReg = i)
    (hP : ∀ t : Fin n, x.mem (Tb + n + t.val) = (π t).val)
    (hτ : PartialAt x.mem Tb (ppzSeedRun φ π seed i)) :
    ∃ y, ExecWithin w detSeedStepCode x y (28 * (encodeClauses φ).length + 27) ∧
      RoundFrame φ C Tb M y ∧ y.regs iReg = i + 1 ∧
      (∀ t : Fin n, y.mem (Tb + n + t.val) = (π t).val) ∧
      PartialAt y.mem Tb (ppzSeedRun φ π seed (i + 1)) := by
  have hw2 : Fits w (Tb + 2 * n) := hw.of_le (by omega)
  have : Fits w (Tb + n + i) := hw.of_le (by omega)
  have : Fits w (Tb + 2 * n) := hw2
  have : Fits w (Tb + 2 * n + i) := hw.of_le (by omega)
  have : Fits w (Tb + (π ⟨i, hi⟩).val) := hw.of_le (by
    have := (π ⟨i, hi⟩).isLt
    omega)
  have : Fits w (i + 1) := hw.of_le (by omega)
  have hPi : x.mem (Tb + n + i) = (π ⟨i, hi⟩).val := hP ⟨i, hi⟩
  have hload : ExecWithin w detLoadVarCode x
      ((x.set addr (Tb + n + i)).set xReg (π ⟨i, hi⟩).val) 2 :=
    WP.execWithin (by
      unfold detLoadVarCode
      wram_exec [hx.pBase_eq, hiReg, hPi]
      rfl)
  set x₁ := (x.set addr (Tb + n + i)).set xReg (π ⟨i, hi⟩).val
  have hx₁f : RoundFrame φ C Tb M x₁ := (hx.set (by decide) _).set (by decide) _
  have hx₁x : x₁.regs xReg = (π ⟨i, hi⟩).val := by wram_simp [x₁]
  have hx₁i : x₁.regs iReg = i := by wram_simp [x₁, hiReg]
  obtain ⟨y₁, hy₁, hym₁, hyres₁⟩ := forcedCode_spec φ (ppzSeedRun φ π seed i) (π ⟨i, hi⟩) x₁
    (hx₁f.scanFrame hx₁x hτ hw2 hT) (hx₁f.cBeg_eq ▸ hx₁f.clauses)
    (hx₁f.cBeg_eq ▸ hx₁f.cEnd_eq ▸ hx₁f.span)
    (hx₁f.cEnd_eq ▸ hw2.of_le (by omega))
  have hy₁f : RoundFrame φ C Tb M y₁ :=
    hx₁f.of_execWithin (by decide) hy₁ fun a _ => congrFun hym₁ a
  have hy₁x : y₁.regs xReg = (π ⟨i, hi⟩).val :=
    (hy₁.regs_eq (by decide : forcedCode.Preserves xReg)).trans hx₁x
  have hy₁i : y₁.regs iReg = i :=
    (hy₁.regs_eq (by decide : forcedCode.Preserves iReg)).trans hx₁i
  have hy₁P : ∀ t : Fin n, y₁.mem (Tb + n + t.val) = (π t).val := fun t => hym₁ ▸ hP t
  have hy₁τ : PartialAt y₁.mem Tb (ppzSeedRun φ π seed i) := hym₁ ▸ hτ
  have hMseed : y₁.mem (Tb + 2 * n + i) = (seed ⟨i, hi⟩).toNat :=
    (hy₁f.rest (Tb + 2 * n + i) (by omega)).trans (hseed ⟨i, hi⟩)
  have hpost (b : Bool)
      (hb : b = (forced φ (ppzSeedRun φ π seed i) (π ⟨i, hi⟩)).getD (seed ⟨i, hi⟩)) :
      (∀ t : Fin n, Function.update y₁.mem (Tb + (π ⟨i, hi⟩).val) b.toNat (Tb + n + t.val) =
        (π t).val) ∧
      PartialAt (Function.update y₁.mem (Tb + (π ⟨i, hi⟩).val) b.toNat) Tb
        (ppzSeedRun φ π seed (i + 1)) := by
    refine ⟨fun t => ?_, fun v => ?_⟩
    · have := hy₁P t
      have := t.isLt
      have := (π ⟨i, hi⟩).isLt
      mem_frame
    · simp only [ppzSeedRun, hi, ↓reduceDIte, ← hb]
      by_cases hv : v = π ⟨i, hi⟩
      · subst hv
        simp only [Function.update_self, optCode]
      · have hne : v.val ≠ (π ⟨i, hi⟩).val := fun e => hv (Fin.ext e)
        have := hy₁τ v
        simp only [Function.update_of_ne hv]
        mem_frame
  unfold detSeedStepCode
  refine WP.exists_execWithin (WP.seq (WP.of_execWithin hload (WP.seq (WP.of_execWithin hy₁ ?_))))
  cases hf : forced φ (ppzSeedRun φ π seed i) (π ⟨i, hi⟩) with
  | none =>
    have hres2 : y₁.regs res = 2 := by simpa [hf, optCode] using hyres₁
    have hbp : Tb + n + n = Tb + 2 * n := by omega
    wram_exec [hy₁f.two_eq, hy₁f.pBase_eq, hy₁f.nReg_eq, hy₁f.tBase_eq, hy₁f.one_eq,
      hy₁x, hy₁i, hres2, hbp, hMseed]
    obtain ⟨hP', hτ'⟩ := hpost (seed ⟨i, hi⟩) (by simp [hf])
    exact ⟨by struct_frame hy₁f, by wram_simp, hP', hτ'⟩
  | some b₀ =>
    have hres_ne : y₁.regs res ≠ 2 := by
      rw [hyres₁, hf]
      cases b₀ <;> decide
    have hres_eq : y₁.regs res = b₀.toNat := by simpa [hf, optCode] using hyres₁
    wram_exec [hy₁f.two_eq, hy₁f.tBase_eq, hy₁f.one_eq, hy₁x, hy₁i, hres_ne, hres_eq]
    obtain ⟨hP', hτ'⟩ := hpost b₀ (by simp [hf])
    exact ⟨by struct_frame hy₁f, by wram_simp, hP', hτ'⟩

private theorem detSeedLoopCode_spec {φ : CNF (Fin n)} {C Tb w : ℕ} {M : ℕ → ℕ}
    (hw : Fits w (Tb + 3 * n)) (hT : 1 ≤ Tb) (π : Equiv.Perm (Fin n)) (seed : Fin n → Bool)
    (hseed : ∀ j : Fin n, M (Tb + 2 * n + j.val) = (seed j).toNat) :
    ∀ (d i : ℕ) (x : Data 32), RoundFrame φ C Tb M x → x.regs iReg = i → i + d = n →
      (∀ t : Fin n, x.mem (Tb + n + t.val) = (π t).val) →
      PartialAt x.mem Tb (ppzSeedRun φ π seed i) →
      ∃ y, ExecWithin w detSeedLoopCode x y (d * (28 * (encodeClauses φ).length + 30) + 2) ∧
        RoundFrame φ C Tb M y ∧
        (∀ t : Fin n, y.mem (Tb + n + t.val) = (π t).val) ∧
        PartialAt y.mem Tb (ppzSeedRun φ π seed n)
  | 0, i, x, hx, hiReg, hd, hP, hτ => by
    obtain rfl : i = n := by omega
    have hc : ¬(Cond.lt iReg nReg).Holds x := by simp [Cond.holds_lt, hx.nReg_eq, hiReg]
    exact ⟨x, (ExecWithin.loop_exit hc).mono (by omega), hx, hP, hτ⟩
  | d + 1, i, x, hx, hiReg, hd, hP, hτ => by
    have hi : i < n := by omega
    have hc : (Cond.lt iReg nReg).Holds x := by simp [Cond.holds_lt, hx.nReg_eq, hiReg, hi]
    obtain ⟨y₁, hy₁, hy₁f, hy₁i, hy₁P, hy₁τ⟩ :=
      detSeedStepCode_spec hw hT π seed hseed hi hx hiReg hP hτ
    obtain ⟨y₂, hy₂, hy₂f, hy₂P, hy₂τ⟩ :=
      detSeedLoopCode_spec hw hT π seed hseed d (i + 1) y₁ hy₁f hy₁i (by omega) hy₁P hy₁τ
    refine ⟨y₂, (ExecWithin.loop_iter hc hy₁ hy₂).mono ?_, hy₂f, hy₂P, hy₂τ⟩
    ring_nf; omega

/-- **Deterministic Word-RAM PPZ Seed-Decoder Specification** (`0` `rand` calls): when `[C, Tb)`
holds `encodeClauses φ`, `[Tb + n, Tb + 2 n)` holds permutation `π`, and `[Tb + 2 n, Tb + 3 n)`
holds `seed`, `detSeedRoundCode` halts deterministically within
`detSeedRoundTime n (encodeClauses φ).length` instructions on `Cslib.WordRAM`, preserving `π` at
`[Tb + n, Tb + 2 n)`, writing `ppzSeedDecode φ π seed` at `Tb`, and setting register `out` to `1`
iff that decoded assignment satisfies `φ`. -/
theorem detSeedRoundCode_spec {φ : CNF (Fin n)} {C Tb w : ℕ} {M : ℕ → ℕ}
    (hw : Fits w (Tb + 3 * n)) (hT : 1 ≤ Tb) (π : Equiv.Perm (Fin n)) (seed : Fin n → Bool)
    (hseed : ∀ j : Fin n, M (Tb + 2 * n + j.val) = (seed j).toNat)
    {x : Data 32} (hx : RoundFrame φ C Tb M x)
    (hP : ∀ t : Fin n, x.mem (Tb + n + t.val) = (π t).val) :
    ∃ y, ExecWithin w detSeedRoundCode x y (detSeedRoundTime n (encodeClauses φ).length) ∧
      RoundFrame φ C Tb M y ∧
      (∀ t : Fin n, y.mem (Tb + n + t.val) = (π t).val) ∧
      assignmentAt y.mem Tb n = ppzSeedDecode φ π seed ∧
      y.regs out = (if φ.eval (ppzSeedDecode φ π seed) then 1 else 0) := by
  have hw2 : Fits w (Tb + 2 * n) := hw.of_le (by omega)
  have h₀ := ExecWithin.copy (B := .standard) (w := w) (d := iReg) (s := zero) (x := x)
  rw [hx.zero_eq] at h₀
  obtain ⟨y₁, hy₁, hy₁f, hy₁P, hy₁v⟩ := detClearLoop_spec hw2 π n (x.set iReg 0)
    (hx.set (by decide) 0) (by simp) hP (by simp)
  have h₁ := ExecWithin.copy (B := .standard) (w := w) (d := iReg) (s := zero) (x := y₁)
  rw [hy₁f.zero_eq] at h₁
  have hτ₀ : PartialAt (y₁.set iReg 0).mem Tb (ppzSeedRun φ π seed 0) :=
    fun v => hy₁v v.val v.isLt
  obtain ⟨y₂, hy₂, hy₂f, hy₂P, hy₂τ⟩ := detSeedLoopCode_spec hw hT π seed hseed n 0 (y₁.set iReg 0)
    (hy₁f.set (by decide) 0) (by simp) (by omega) hy₁P hτ₀
  have hbits : ∀ v < n, y₂.mem (Tb + v) ≤ 1 := by
    intro v hv
    have hv' := hy₂τ ⟨v, hv⟩
    rw [ppzSeedRun_self] at hv'
    simp only [optCode] at hv'
    rw [hv']
    exact Bool.toNat_le _
  have hassn : assignmentAt y₂.mem Tb n = ppzSeedDecode φ π seed := by
    funext v
    have hv' := hy₂τ v
    rw [ppzSeedRun_self] at hv'
    simp only [assignmentAt, hv', optCode]
    cases ppzSeedDecode φ π seed v <;> rfl
  obtain ⟨y₃, hy₃, hym₃, hy₃f, hyout₃⟩ := roundCheck_exec hw2 hT hy₂f hbits
  refine ⟨y₃, ?_, hy₃f, fun t => hym₃ ▸ hy₂P t, hym₃ ▸ hassn, hassn ▸ hyout₃⟩
  refine (h₀.seq (hy₁.seq (h₁.seq (hy₂.seq hy₃)))).mono ?_
  simp only [detSeedRoundTime]; ring_nf; omega

/-! ### Section 4: Global Greedy Hamming Covering Code and `(2 - 2/(k+1))^n` Leaf Bound -/

/-- Deterministic depth-`r` local-search ball explorer around center `σ`: branches over all
literals of `Cslib.Complexity.Schoening.firstUnsat φ σ`. -/
@[expose] def detBallSearch (φ : CNF (Fin n)) : ℕ → (Fin n → Bool) → Option (Fin n → Bool)
  | 0, σ => if φ.eval σ then some σ else none
  | r + 1, σ =>
    match Cslib.Complexity.Schoening.firstUnsat φ σ with
    | none => some σ
    | some c => c.findSome? fun l => detBallSearch φ r (Function.update σ l.1 (!σ l.1))

/-- Number of search-tree leaves inspected by the full depth-`r` ball search rooted at `σ`
(counting `1` leaf at the root when `firstUnsat` encounters an empty clause `[]`). -/
@[expose] def detBallLeaves (φ : CNF (Fin n)) : ℕ → (Fin n → Bool) → ℕ
  | 0, _ => 1
  | r + 1, σ =>
    match Cslib.Complexity.Schoening.firstUnsat φ σ with
    | none => 1
    | some [] => 1
    | some (l :: ls) =>
      ((l :: ls).map fun lit => detBallLeaves φ r (Function.update σ lit.1 (!σ lit.1))).sum

/-- Soundness of `detBallSearch`: every assignment returned satisfies `φ`. -/
theorem eval_of_detBallSearch_eq_some {φ : CNF (Fin n)} {r : ℕ} {σ τ : Fin n → Bool}
    (h : detBallSearch φ r σ = some τ) : φ.eval τ = true := by
  induction r generalizing σ with
  | zero =>
    simp only [detBallSearch] at h
    split_ifs at h with hsat
    · obtain rfl := Option.some.inj h; exact hsat
  | succ r ih =>
    simp only [detBallSearch] at h
    cases hfu : Cslib.Complexity.Schoening.firstUnsat φ σ with
    | none =>
      rw [hfu] at h
      obtain rfl := Option.some.inj h
      exact (CNF.eval_eq_true_iff _ _).mpr fun c hc => by
        simpa [Cslib.Complexity.Schoening.firstUnsat] using List.find?_eq_none.mp hfu c hc
    | some c =>
      rw [hfu] at h
      obtain ⟨l, -, hl⟩ := List.exists_of_findSome?_eq_some h
      exact ih hl

private theorem isSome_findSome?_of_mem {α β : Type*} {xs : List α} {f : α → Option β} {a : α}
    (ha : a ∈ xs) (hf : (f a).isSome = true) : (xs.findSome? f).isSome = true := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.findSome?_cons]
    cases hx : f x with
    | some _ => rfl
    | none =>
      rcases List.mem_cons.mp ha with rfl | ha'
      · simp [hx] at hf
      · exact ih ha'

/-- Completeness of `detBallSearch`: if `σs` satisfies `φ` within Hamming distance `r` of `σ`,
`detBallSearch φ r σ` returns a satisfying assignment. -/
theorem detBallSearch_isSome_of_hammingDist_le {φ : CNF (Fin n)} {σs : Fin n → Bool}
    (hs : φ.eval σs = true) {r : ℕ} {σ : Fin n → Bool} (hd : hammingDist σ σs ≤ r) :
    (detBallSearch φ r σ).isSome = true := by
  induction r generalizing σ with
  | zero =>
    simp [detBallSearch, hammingDist_eq_zero.mp (Nat.le_zero.mp hd), hs]
  | succ r ih =>
    simp only [detBallSearch]
    cases hfu : Cslib.Complexity.Schoening.firstUnsat φ σ with
    | none => rfl
    | some c =>
      have hc : c ∈ φ := List.mem_of_find?_eq_some hfu
      have hcσ : ∀ l ∈ c, σ l.1 ≠ l.2 := fun l hl hl' =>
        absurd ((Clause.eval_eq_true_iff σ c).mpr ⟨l, hl, hl'⟩)
          (by simpa [Cslib.Complexity.Schoening.firstUnsat] using List.find?_some hfu)
      obtain ⟨l, hl, hls⟩ :=
        (Clause.eval_eq_true_iff σs c).mp ((CNF.eval_eq_true_iff σs φ).mp hs c hc)
      have hne : σ l.1 ≠ σs l.1 := hls ▸ hcσ l hl
      have hd' : hammingDist (Function.update σ l.1 (!σ l.1)) σs ≤ r := by
        rw [(flipOn_singleton l.1 σ).symm, hammingDist_flip, ite_eq_right hne]
        have hpos : 0 < hammingDist σ σs :=
          Nat.pos_of_ne_zero fun h0 => hne (congrFun (hammingDist_eq_zero.mp h0) l.1)
        omega
      exact isSome_findSome?_of_mem hl (ih hd')

/-- Leaf count bound: on a `k`-CNF (`k ≥ 1`), `detBallLeaves φ r σ ≤ k ^ r`. -/
theorem detBallLeaves_le_pow {k : ℕ} (hk : 1 ≤ k) {φ : CNF (Fin n)}
    (hlen : ∀ c ∈ φ, c.length ≤ k) (r : ℕ) (σ : Fin n → Bool) :
    detBallLeaves φ r σ ≤ k ^ r := by
  induction r generalizing σ with
  | zero => simp [detBallLeaves]
  | succ r ih =>
    simp only [detBallLeaves]
    cases hfu : Cslib.Complexity.Schoening.firstUnsat φ σ with
    | none => exact Nat.one_le_pow _ _ hk
    | some c =>
      cases c with
      | nil => exact Nat.one_le_pow _ _ hk
      | cons l₀ ls₀ =>
        have hc : (l₀ :: ls₀).length ≤ k := hlen _ (List.mem_of_find?_eq_some hfu)
        have hsum_le : ∀ ls : List (Literal (Fin n)),
            (ls.map fun l => detBallLeaves φ r (Function.update σ l.1 (!σ l.1))).sum ≤
              ls.length * k ^ r := by
          intro ls
          induction ls with
          | nil => simp
          | cons l ls ihls =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have := ih (Function.update σ l.1 (!σ l.1))
            omega
        calc
          ((l₀ :: ls₀).map fun l => detBallLeaves φ r (Function.update σ l.1 (!σ l.1))).sum ≤
              (l₀ :: ls₀).length * k ^ r := hsum_le _
          _ ≤ k * k ^ r := Nat.mul_le_mul_right _ hc
          _ = k ^ (r + 1) := by rw [pow_succ']

private def allAssigns : (m : ℕ) → List (Fin m → Bool)
  | 0 => [Fin.elim0]
  | m + 1 => (allAssigns m).map (Fin.cons false) ++ (allAssigns m).map (Fin.cons true)

private theorem mem_allAssigns : ∀ (m : ℕ) (σ : Fin m → Bool), σ ∈ allAssigns m
  | 0, σ => by
    have : σ = Fin.elim0 := funext fun i => i.elim0
    simp [allAssigns, this]
  | m + 1, σ => by
    rw [allAssigns, List.mem_append, List.mem_map, List.mem_map, ← Fin.cons_self_tail σ]
    cases σ 0
    · exact Or.inl ⟨Fin.tail σ, mem_allAssigns m _, rfl⟩
    · exact Or.inr ⟨Fin.tail σ, mem_allAssigns m _, rfl⟩

private theorem card_hammingBall_eq_ballSize (r : ℕ) (y : Fin n → Bool) :
    (univ.filter fun c : Fin n → Bool => hammingDist c y ≤ r).card = ballSize n r := by
  have hcancel : ∀ a b : Fin n → Bool, a + b + b = a := fun a b =>
    funext fun i => by change (a i + b i) + b i = a i; cases a i <;> cases b i <;> decide
  rw [← card_filter_weight_le_eq_ballSize n r]
  refine card_nbij' (fun c => c + y) (fun z => z + y)
    (fun c hc => mem_filter.mpr ⟨mem_univ _, by
      rw [← hammingDist_eq_weight_add]; exact (mem_filter.mp hc).2⟩)
    (fun z hz => mem_filter.mpr ⟨mem_univ _, by
      rw [hammingDist_eq_weight_add, hcancel z y]; exact (mem_filter.mp hz).2⟩)
    (fun c _ => hcancel c y)
    (fun z _ => hcancel z y)

private theorem ballSize_le_two_pow (n r : ℕ) : ballSize n r ≤ 2 ^ n := by
  rw [← card_filter_weight_le_eq_ballSize n r]
  exact (card_le_univ _).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool])

/-- Global greedy Hamming covering code on `{0, 1}^n` at radius `r`, instantiating
`Cslib.Algorithms.Lean.SetCover.greedy` over `ℚ` with unit weights [Chvátal][Chvatal1979;
WilliamsonShmoys2011]: note that this scans all `2^n` candidate centers and ground points globally
(`> 2^{2n}` construction work, slower than brute-force search), rather than the block-partitioned
covering-code construction of [Dantsin et al.][DantsinEtAl2002]. Block-partitioned `Cslib.WordRAM`
code construction remains an open follow-up gap (tracked in #2389). -/
def greedyCoveringCode (n r : ℕ) : List (Fin n → Bool) :=
  Cslib.Algorithms.Lean.SetCover.greedy
    (fun c : Fin n → Bool => univ.filter fun y => hammingDist c y ≤ r)
    (fun _ => (1 : ℚ))
    (allAssigns n)
    univ

/-- Every `y : Fin n → Bool` lies within Hamming distance `r` of some center in
`greedyCoveringCode n r`. -/
theorem mem_greedyCoveringCode_cover (n r : ℕ) (y : Fin n → Bool) :
    ∃ c ∈ greedyCoveringCode n r, hammingDist c y ≤ r := by
  obtain ⟨c, hc, hy⟩ := Cslib.Algorithms.Lean.SetCover.greedy_covers
    (S := fun c : Fin n → Bool => univ.filter fun z => hammingDist c z ≤ r)
    (w := fun _ => (1 : ℚ)) (J := allAssigns n) (U := univ)
    (fun a _ => ⟨a, mem_allAssigns n a, by simp⟩) y (mem_univ y)
  exact ⟨c, hc, (mem_filter.mp hy).2⟩

/-- `greedyCoveringCode n r` contains at most `2 ^ n` codewords. -/
theorem length_greedyCoveringCode_le_two_pow (n r : ℕ) :
    (greedyCoveringCode n r).length ≤ 2 ^ n := by
  simpa [greedyCoveringCode, Fintype.card_fin, Fintype.card_bool] using
    (Cslib.Algorithms.Lean.SetCover.length_greedy_le
      (S := fun c : Fin n → Bool => univ.filter fun y => hammingDist c y ≤ r)
      (w := fun _ => (1 : ℚ)) (J := allAssigns n) (U := univ))

/-- **Chvátal harmonic size bound on `greedyCoveringCode`** ([Chvatal1979];
[Williamson and Shmoys, Theorem 1.12][WilliamsonShmoys2011]): instantiating
`Cslib.Algorithms.Lean.SetCover.sum_greedy_le_harmonic_mul_fractional` with the uniform fractional
cover `x _ = (ballSize n r)⁻¹` bounds `(greedyCoveringCode n r).length` by
`H(ballSize n r) · 2^n / ballSize n r` in `ℚ`. -/
theorem length_greedyCoveringCode_le_harmonic (n r : ℕ) :
    ((greedyCoveringCode n r).length : ℚ) ≤
      harmonic (ballSize n r) * ((2 : ℚ) ^ n / ballSize n r) := by
  let S : (Fin n → Bool) → Finset (Fin n → Bool) :=
    fun c => univ.filter fun y => hammingDist c y ≤ r
  have hlen : ((greedyCoveringCode n r).length : ℚ) =
      ((Cslib.Algorithms.Lean.SetCover.greedy S (fun _ => (1 : ℚ)) (allAssigns n) univ).map
        (fun _ => (1 : ℚ))).sum := by
    simp [greedyCoveringCode, S]
  have hVpos : (0 : ℚ) < ballSize n r := by exact_mod_cast ballSize_pos n r
  have hbound := Cslib.Algorithms.Lean.SetCover.sum_greedy_le_harmonic_mul_fractional
    (S := S) (w := fun _ => (1 : ℚ)) (J := allAssigns n) (U := univ) (C := univ)
    (x := fun _ => (ballSize n r : ℚ)⁻¹) (d := ballSize n r)
    (fun _ _ => zero_le_one)
    (fun c _ => mem_allAssigns n c)
    (fun _ _ => by positivity)
    (fun y _ => by
      have hcard : (univ.filter fun c : Fin n → Bool => y ∈ S c).card = ballSize n r := by
        simpa only [S, mem_filter, mem_univ, true_and] using card_hammingBall_eq_ballSize r y
      rw [sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ hVpos.ne'])
    (fun c _ => by
      have hsym : (S c ∩ univ).card =
          (univ.filter fun y : Fin n → Bool => hammingDist y c ≤ r).card := by
        rw [inter_univ]
        exact congrArg card (filter_congr fun y _ => by rw [hammingDist_comm])
      rw [hsym, card_hammingBall_eq_ballSize])
  rw [hlen]
  refine hbound.trans (le_of_eq ?_)
  congr 1
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]

/-- **Logarithmic size bound on `greedyCoveringCode`**: over `ℝ`,
`greedyCoveringCode n r` has at most `(1 + n ln 2) · 2^n / ballSize n r` centers. -/
theorem length_greedyCoveringCode_le (n r : ℕ) :
    ((greedyCoveringCode n r).length : ℝ) ≤
      (1 + (n : ℝ) * Real.log 2) * ((2 : ℝ) ^ n / ballSize n r) := by
  have hrat : (((greedyCoveringCode n r).length : ℚ) : ℝ) ≤
      ((harmonic (ballSize n r) * ((2 : ℚ) ^ n / ballSize n r) : ℚ) : ℝ) := by
    exact_mod_cast length_greedyCoveringCode_le_harmonic n r
  push_cast at hrat
  have hVpos : (0 : ℝ) < ballSize n r := by exact_mod_cast ballSize_pos n r
  have hVle : (ballSize n r : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast ballSize_le_two_pow n r
  have hlog : Real.log (ballSize n r) ≤ (n : ℝ) * Real.log 2 :=
    (Real.log_le_log hVpos hVle).trans_eq (Real.log_pow 2 n)
  have hharm : (harmonic (ballSize n r) : ℝ) ≤ 1 + (n : ℝ) * Real.log 2 :=
    (harmonic_le_one_add_log (ballSize n r)).trans (by linarith)
  exact hrat.trans (mul_le_mul_of_nonneg_right hharm (by positivity))

/-- Unpartitioned covering-code local-search `k`-SAT procedure (combinatorial step after
[Dantsin et al.][DantsinEtAl2002], not a sub-`2^n`-time solver): runs depth-`r` deterministic ball
search `detBallSearch` at radius `r = n / (k + 1)` across `greedyCoveringCode n (n / (k + 1))`.
Constructing `greedyCoveringCode` globally over `{0, 1}^n` enumerates all `2^n` points (`> 2^{2n}`
work, slower than brute force) rather than Dantsin et al.'s block-partitioned construction;
block-partitioned `Cslib.WordRAM` code construction remains an open follow-up gap (#2389). -/
@[expose] def coveringCodeKSAT (k : ℕ) (φ : CNF (Fin n)) : Option (Fin n → Bool) :=
  (greedyCoveringCode n (n / (k + 1))).findSome? (detBallSearch φ (n / (k + 1)))

/-- Total post-construction search-tree leaves inspected across all centers of
`coveringCodeKSAT k φ`. -/
@[expose] def coveringCodeKSATLeaves (k : ℕ) (φ : CNF (Fin n)) : ℕ :=
  ((greedyCoveringCode n (n / (k + 1))).map (detBallLeaves φ (n / (k + 1)))).sum

/-- Soundness of `coveringCodeKSAT`: every assignment returned satisfies `φ`. -/
theorem eval_of_coveringCodeKSAT_eq_some {k : ℕ} {φ : CNF (Fin n)} {τ : Fin n → Bool}
    (h : coveringCodeKSAT k φ = some τ) : φ.eval τ = true := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  exact eval_of_detBallSearch_eq_some hc

/-- **Exact decision and witness completeness of `coveringCodeKSAT`**: returns `some τ` (which
satisfies `φ`) if and only if `φ` is satisfiable. -/
theorem coveringCodeKSAT_complete_iff (k : ℕ) (φ : CNF (Fin n)) :
    (coveringCodeKSAT k φ).isSome = true ↔ φ.Satisfiable := by
  constructor
  · intro hs
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨τ, eval_of_coveringCodeKSAT_eq_some hτ⟩
  · rintro ⟨σs, hσs⟩
    obtain ⟨c, hc, hd⟩ := mem_greedyCoveringCode_cover n (n / (k + 1)) σs
    exact isSome_findSome?_of_mem hc (detBallSearch_isSome_of_hammingDist_le hσs hd)

private theorem pow_succ_le_three_mul_ballSize_mul_pow {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ((k : ℝ) + 1) ^ n ≤
      3 * (n + 1 : ℝ) * (ballSize n (n / (k + 1)) : ℝ) * (k : ℝ) ^ (n - n / (k + 1)) := by
  set m := n / (k + 1)
  set e := n % (k + 1)
  have hdiv : (k + 1) * m + e = n := Nat.div_add_mod n (k + 1)
  have he_lt : e < k + 1 := Nat.mod_lt n (by omega)
  have hmode := Cslib.Complexity.Schoening.pow_le_choose_mul (k := k + 1) (by omega) m
  have hkm : (k + 1) * m - m = k * m := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
  have hkm_le : (k + 1) * m ≤ n := hdiv ▸ Nat.le_add_right _ _
  have hm_le : m ≤ (k + 1) * m := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.le_add_left _ _
  have hnm : n - m = k * m + e := by
    rw [← hkm, ← hdiv, (Nat.sub_add_comm hm_le).symm]
  have hchoose_ball : ((k + 1) * m).choose m ≤ ballSize n m :=
    (Nat.choose_le_choose m hkm_le).trans
      (single_le_sum (f := fun j => n.choose j) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_self m)))
  have hnat : (k + 1) ^ ((k + 1) * m) * k ^ e ≤ ballSize n m * k ^ (n - m) * (n + 1) := by
    rw [hkm] at hmode
    calc
      (k + 1) ^ ((k + 1) * m) * k ^ e ≤
          (((k + 1) * m).choose m * k ^ (k * m) * ((k + 1) * m + 1)) * k ^ e :=
        Nat.mul_le_mul_right _ hmode
      _ = ((k + 1) * m).choose m * (k ^ (k * m) * k ^ e) * ((k + 1) * m + 1) := by ring
      _ ≤ ballSize n m * (k ^ (k * m) * k ^ e) * (n + 1) := by gcongr
      _ = ballSize n m * k ^ (n - m) * (n + 1) := by rw [← pow_add, ← hnm]
  have hnatR : ((k : ℝ) + 1) ^ ((k + 1) * m) * (k : ℝ) ^ e ≤
      (ballSize n m : ℝ) * (k : ℝ) ^ (n - m) * (n + 1 : ℝ) := by exact_mod_cast hnat
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hrem : (((k : ℝ) + 1) / k) ^ e ≤ 3 := by
    have h1 : ((k : ℝ) + 1) / k = 1 / (k : ℝ) + 1 := by field_simp; ring
    calc
      (((k : ℝ) + 1) / k) ^ e ≤ Real.exp (1 / (k : ℝ)) ^ e := by
        rw [h1]; exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp ((e : ℝ) * (1 / (k : ℝ))) := by rw [Real.exp_natCast_mul]
      _ ≤ Real.exp 1 := by
        rw [Real.exp_le_exp, ← mul_div_assoc, mul_one, div_le_one hk0]
        exact_mod_cast (by omega : e ≤ k)
      _ ≤ 3 := Real.exp_one_lt_three.le
  have hrem_mul : ((k : ℝ) + 1) ^ e ≤ 3 * (k : ℝ) ^ e := by
    rwa [div_pow, div_le_iff₀ (by positivity)] at hrem
  calc
    ((k : ℝ) + 1) ^ n = ((k : ℝ) + 1) ^ ((k + 1) * m) * ((k : ℝ) + 1) ^ e := by
      rw [← hdiv, pow_add]
    _ ≤ ((k : ℝ) + 1) ^ ((k + 1) * m) * (3 * (k : ℝ) ^ e) := by gcongr
    _ = 3 * (((k : ℝ) + 1) ^ ((k + 1) * m) * (k : ℝ) ^ e) := by ring
    _ ≤ 3 * ((ballSize n m : ℝ) * (k : ℝ) ^ (n - m) * (n + 1 : ℝ)) := by gcongr
    _ = 3 * (n + 1 : ℝ) * (ballSize n m : ℝ) * (k : ℝ) ^ (n - m) := by ring

/-- **Post-construction `(2 - 2 / (k + 1)) ^ n` search-tree leaf bound for `coveringCodeKSAT`**
(combinatorial leaf-count step after [Dantsin et al.][DantsinEtAl2002], **not** a `Cslib.WordRAM` or
multi-tape Turing machine total runtime bound): for every `k`-CNF `φ` (`k ≥ 1`) on `n` variables,
`coveringCodeKSATLeaves k φ ≤ 3 (n + 1) (1 + n ln 2) (2 - 2 / (k + 1))^n`. This certifies only the
post-construction `coveringCodeKSATLeaves` tree-leaf count; global construction of
`greedyCoveringCode` enumerates all `2^n` points (`> 2^{2n}` work, slower than brute force) rather
than Dantsin et al.'s block-partitioned construction, and block-partitioned `Cslib.WordRAM` code
construction remains an open follow-up gap. -/
theorem coveringCodeKSAT_leaves_le {k : ℕ} (hk : 1 ≤ k) {φ : CNF (Fin n)}
    (hlen : ∀ c ∈ φ, c.length ≤ k) :
    (coveringCodeKSATLeaves k φ : ℝ) ≤
      3 * (n + 1 : ℝ) * (1 + (n : ℝ) * Real.log 2) * (2 - 2 / ((k : ℝ) + 1)) ^ n := by
  set m := n / (k + 1)
  have hm_le : m ≤ n := Nat.div_le_self n (k + 1)
  have hleaves_nat : coveringCodeKSATLeaves k φ ≤ (greedyCoveringCode n m).length * k ^ m := by
    unfold coveringCodeKSATLeaves
    have hlist : ∀ cs : List (Fin n → Bool),
        (cs.map (detBallLeaves φ m)).sum ≤ cs.length * k ^ m := by
      intro cs
      induction cs with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have := detBallLeaves_le_pow hk hlen m c
        omega
    exact hlist _
  have hVpos : (0 : ℝ) < ballSize n m := by exact_mod_cast ballSize_pos n m
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hball := pow_succ_le_three_mul_ballSize_mul_pow hk n
  have hratio : ((2 : ℝ) ^ n / ballSize n m) * (k : ℝ) ^ m ≤
      3 * (n + 1 : ℝ) * (2 - 2 / ((k : ℝ) + 1)) ^ n := by
    have h2sub : 2 - 2 / ((k : ℝ) + 1) = 2 * (k : ℝ) / ((k : ℝ) + 1) := by field_simp; ring
    rw [h2sub, div_pow, div_mul_eq_mul_div, ← mul_div_assoc,
      div_le_div_iff₀ hVpos (pow_pos hk1_pos n)]
    have hkm_eq : (k : ℝ) ^ m * (k : ℝ) ^ (n - m) = (k : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hm_le]
    calc
      (2 : ℝ) ^ n * (k : ℝ) ^ m * ((k : ℝ) + 1) ^ n ≤
          (2 : ℝ) ^ n * (k : ℝ) ^ m *
            (3 * (n + 1 : ℝ) * (ballSize n m : ℝ) * (k : ℝ) ^ (n - m)) := by gcongr
      _ = 3 * (n + 1 : ℝ) * ((2 : ℝ) ^ n * ((k : ℝ) ^ m * (k : ℝ) ^ (n - m))) *
            (ballSize n m : ℝ) := by ring
      _ = 3 * (n + 1 : ℝ) * (2 * (k : ℝ)) ^ n * (ballSize n m : ℝ) := by rw [hkm_eq, mul_pow]
  have hcode := length_greedyCoveringCode_le n m
  have hlog_nn : 0 ≤ 1 + (n : ℝ) * Real.log 2 := add_nonneg zero_le_one
    (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by norm_num)))
  calc
    (coveringCodeKSATLeaves k φ : ℝ) ≤ ((greedyCoveringCode n m).length : ℝ) * (k : ℝ) ^ m := by
      exact_mod_cast hleaves_nat
    _ ≤ ((1 + (n : ℝ) * Real.log 2) * ((2 : ℝ) ^ n / ballSize n m)) * (k : ℝ) ^ m := by gcongr
    _ = (1 + (n : ℝ) * Real.log 2) * (((2 : ℝ) ^ n / ballSize n m) * (k : ℝ) ^ m) := by ring
    _ ≤ (1 + (n : ℝ) * Real.log 2) * (3 * (n + 1 : ℝ) * (2 - 2 / ((k : ℝ) + 1)) ^ n) := by gcongr
    _ = 3 * (n + 1 : ℝ) * (1 + (n : ℝ) * Real.log 2) * (2 - 2 / ((k : ℝ) + 1)) ^ n := by ring

end Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation
