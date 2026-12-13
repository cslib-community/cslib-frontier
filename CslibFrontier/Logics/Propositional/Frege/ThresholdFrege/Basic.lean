/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Basic.Calculus
public import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Basic.Formula
public import CslibFrontier.Logics.Propositional.Pigeonhole
import CslibFrontier.Logics.Propositional.Frege.BoundedDepthPHP
import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Basic.PHPTable
import Mathlib.Tactic.Ring

/-!
# One-sided Tait-style `TC⁰`-Frege: soundness, completeness, and stretched-exponential separation
from `AC⁰`-Frege

This module defines a one-sided Tait-style bounded-depth threshold Frege proof system
(`Cslib.Logic.PL.TCFormula` / `Cslib.Logic.PL.TC0Frege`) over unbounded-fan-in De Morgan formulas
with **ordered** input lists, **pushed-down negation**, and exact counting threshold gates
`Th_k(f₁, …, fₘ)` (`Cslib.Logic.PL.TCFormula.atLeast`), together with an explicit depth-`3`,
polynomial-size refutation of the pigeonhole principle `PHP^{n+1}_n` and an unconditional
stretched-exponential separation from bounded-depth `AC⁰`-Frege (`PHP.DMFrege`).

## Submodules

* `CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Basic.Formula`: `TCFormula` syntax,
  evaluation, negation duality, `subSize`, `depth`, and `ofDM` / `ofClause`.
* `CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Basic.Calculus`: `TC0Frege.IsRule`,
  `TC0Frege.IsProof`, soundness, `PHP.DMFrege.IsProof.toTC0Frege`, and depth-`1` CNF completeness.
* `CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Basic.DepthProof` and
  `CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Basic.PHPTable`: internal depth-`3`
  proof-state combinators and `PHP^{n+1}_n` hole-occupancy monotonicity tables.

## Model, resource conventions, and source attribution

* **Syntax and semantics (`TCFormula`):** `TCFormula V` has constructors `.lit`, `.or`, `.and`, and
  `.atLeast k fs` over ordered lists `fs : List (TCFormula V)` (so duplicate inputs are counted
  with multiplicity). Negation `TCFormula.neg` is pushed down to literals via De Morgan's laws and
  threshold duality `(atLeast k fs).neg = atLeast (fs.length + 1 - k) (fs.map neg)`. Boolean
  duality `f.neg.eval σ = !f.eval σ` holds for every `k : ℕ`; syntactic involution holds when
  `k ≤ fs.length + 1` and truncates above arity (for instance, `(atLeast 2 []).neg.neg =
  atLeast 1 []`).
* **Resource conventions:** `TCFormula.subSize` counts syntax-tree nodes, treating each indexed
  threshold gate `atLeast k fs` as a **single symbol** (cost `1 + (fs.map subSize).sum`), and
  `TC0Frege.proofSize` sums `TCFormula.subSize` over all lines of a proof. `TCFormula.depth`
  counts nesting of non-empty connectives (`.or`, `.and`, `.atLeast`), with literals and nullary
  connectives at depth `0`.
* **Proof system (`TC0Frege.IsProof` / `TC0Frege.rules`):** One-sided Tait-style disjunction
  calculus extending `PHP.DMFrege.IsProof` (`excludedMiddle`, `weaken`, `orMerge`, `orUnmerge`,
  `andIntro`, `cut`) with six one-sided recursive threshold axiom schemata (`atLeastZero`,
  `atLeastNil`, `atLeastConsIntroRight`, `atLeastConsIntroLeft`, `atLeastConsElimHead`,
  `atLeastConsElimTail`). `TC0Frege.IsProof` is defined directly as
  `Cslib.Logic.PL.LineProof (TC0Frege.rules V) {f | f ∈ Γ} L`, which supplies soundness
  (`TC0Frege.IsProof.eval`), linear-line depth-`1` simulation of Resolution via
  `CNF.IsProof.dmFrege` (`CNF.IsProof.tc0frege`), and depth-`1` completeness on unsatisfiable CNFs
  (`CNF.exists_tc0frege_refutation_iff_not_satisfiable`).
* **Source attribution:** The threshold-Frege calculus, its recursive threshold axiomatization, and
  the existence of polynomial-size constant-depth PHP refutations are inspired by
  [Bonet, Pitassi, and Raz][BonetPitassiRaz2000] (§2, Definitions 2.1–2.2, pp. 1944–1945; proof of
  Claim 7.41, final paragraph, p. 1964). Bonet–Pitassi–Raz §2 defines a two-sided calculus with
  unordered multiset gate inputs, separate negation and binary parity (`⊕_0`, `⊕_1`) connectives,
  and left/right threshold inference rules; on p. 1964, Claim 7.41 proves modular-residue
  cancellation and the final paragraph of its proof invokes efficient `TC⁰`-Frege PHP proofs as
  background without supplying this explicit construction or its depth/size constants.
  The explicit depth-`3`, `2000 * (n + 2)^5` tree-node-count refutation
  (`TC0Frege.pigeonhole_refutableInDepthAndSize`) and the combined separation theorems
  (`TC0Frege.stretchedExponential_separation_from_DMFrege`,
  `TC0Frege.not_exists_polynomiallyBounded_dmFrege_simulates_pigeonhole`) are library-original
  results for the stated one-sided Tait-style `TC0Frege` calculus, directly depending on the
  existing Lean `PHP.DMFrege` lower bound in
  `CslibFrontier/Logics/Propositional/Frege/BoundedDepthPHP.lean`
  (`PHP.DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation` and
  `PHP.DMFrege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation`, whose background sources
  [Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993] and
  [Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] use different proof systems, PHP variants,
  and depth/size conventions).

## Main definitions

* `Cslib.Logic.PL.TCFormula`: threshold De Morgan formulas with `eval`, `neg`, `subSize`, `depth`,
  `ofDM`, `ofClause`.
* `Cslib.Logic.PL.TC0Frege.IsRule`, `Cslib.Logic.PL.TC0Frege.rules`,
  `Cslib.Logic.PL.TC0Frege.IsProof`, `Cslib.Logic.PL.TC0Frege.proofSize`,
  `Cslib.Logic.PL.TC0Frege.RefutableInDepthAndSize`.
* `Cslib.Logic.PL.TC0Frege.phpHypotheses`, `Cslib.Logic.PL.TC0Frege.phpSizeBound`.

## Main results

* `Cslib.Logic.PL.TC0Frege.rules_sound`, `Cslib.Logic.PL.TC0Frege.IsProof.eval`,
  `Cslib.Logic.PL.CNF.not_satisfiable_of_tc0frege`, `Cslib.Logic.PL.CNF.IsProof.tc0frege`,
  `Cslib.Logic.PL.CNF.exists_tc0frege_refutation_iff_not_satisfiable`: soundness, depth-`1`
  linear-line simulation of Resolution, and depth-`1` completeness on CNFs.
* `Cslib.Logic.PL.PHP.DMFrege.IsProof.toTC0Frege`: exact embedding of `AC⁰`-Frege into
  `TC⁰`-Frege preserving depth and total tree-node size.
* `Cslib.Logic.PL.TC0Frege.pigeonhole_refutableInDepthAndSize`: explicit depth-`3`,
  `2000 * (n + 2)^5` tree-node-count `TC0Frege` refutation of `PHP^{n+1}_n`.
* `Cslib.Logic.PL.TC0Frege.stretchedExponential_separation_from_DMFrege`,
  `Cslib.Logic.PL.TC0Frege.not_exists_polynomiallyBounded_dmFrege_simulates_pigeonhole`:
  unconditional stretched-exponential separation of depth-`3` `TC0Frege` over bounded-depth
  `PHP.DMFrege` on `PHP^{n+1}_n` under tree-node-count size.

## References

* [M. L. Bonet, T. Pitassi, R. Raz, *On interpolation and automatization for Frege systems*]
  [BonetPitassiRaz2000]
* [T. Pitassi, P. Beame, R. Impagliazzo, *Exponential lower bounds for the pigeonhole
  principle*][PitassiBeameImpagliazzo1993]
* [J. Krajíček, P. Pudlák, A. Woods, *An exponential lower bound to the size of bounded depth
  Frege proofs of the pigeonhole principle*][KrajicekPudlakWoods1995]
-/

public section

namespace Cslib.Logic.PL

open Cslib.Logic.PL.PHP

namespace TC0Frege

/-- Pigeonhole hypotheses `PHP^{n+1}_n` in `TCFormula`, matching
`((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause).map TCFormula.ofDM` via `List.map_map`. -/
@[expose] def phpHypotheses (n : ℕ) : List (TCFormula (Fin (n + 1) × Fin n)) :=
  (CNF.pigeonhole (n + 1) n).map TCFormula.ofClause

private theorem mem_phpHypotheses {n : ℕ} {f : TCFormula (Fin (n + 1) × Fin n)} :
    f ∈ phpHypotheses n ↔
      (∃ i : Fin (n + 1), f = .or ((List.finRange n).map fun j => .lit (i, j) true)) ∨
      (∃ (i i' : Fin (n + 1)) (j : Fin n),
        i < i' ∧ f = .or [.lit (i, j) false, .lit (i', j) false]) := by
  rw [phpHypotheses, List.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rcases CNF.mem_pigeonhole.mp hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
    · exact Or.inl ⟨i, by simp [TCFormula.ofClause_eq_or, CNF.pigeonClause, List.map_map,
        Function.comp_def]⟩
    · exact Or.inr ⟨i, i', j, hii', by simp [TCFormula.ofClause_eq_or, CNF.holeClause]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩)
    · refine ⟨CNF.pigeonClause n i, CNF.mem_pigeonhole.mpr (Or.inl ⟨i, rfl⟩), ?_⟩
      simp [TCFormula.ofClause_eq_or, CNF.pigeonClause, List.map_map, Function.comp_def]
    · refine ⟨CNF.holeClause i i' j, CNF.mem_pigeonhole.mpr (Or.inr ⟨i, i', j, hii', rfl⟩), ?_⟩
      simp [TCFormula.ofClause_eq_or, CNF.holeClause]

section PHPRefutation

private theorem derive_shift_base_row {n r : ℕ} (hr : r < n + 1) (K : ℕ)
    (st : DepthProof (phpHypotheses n) 3)
    (hpig : .or (pigeonPrefix n ⟨r, hr⟩ n) ∈ st.lines) :
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' (K * (n + 5)) ∧
      ∀ k < K, .or ((TCFormula.atLeast k []).neg :: .atLeast (k + 1) [] ::
        pigeonPrefix n ⟨r, hr⟩ n) ∈ st'.lines := by
  let P (L : List (TCFormula (Fin (n + 1) × Fin n))) (k : ℕ) : Prop :=
    .or ((TCFormula.atLeast k []).neg :: .atLeast (k + 1) [] :: pigeonPrefix n ⟨r, hr⟩ n) ∈ L
  exact DepthProof.collect_lt P (fun hsub h => hsub h) (n + 5) K st fun k _ sB hsub => by
    have hd_tgt : (TCFormula.or ((TCFormula.atLeast k []).neg :: .atLeast (k + 1) [] ::
        pigeonPrefix n ⟨r, hr⟩ n)).depth ≤ 3 :=
      TCFormula.depth_or_le fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · simp
        · simp
        · exact (depth_mem_pigeonPrefix hx).trans (by omega)
    obtain ⟨sC, eC, hmC⟩ := step_weaken sB (hsub hpig)
      (fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) hd_tgt
    have hsz : (TCFormula.or ((TCFormula.atLeast k []).neg :: .atLeast (k + 1) [] ::
        pigeonPrefix n ⟨r, hr⟩ n)).subSize ≤ n + 5 := by
      have hp := subSize_or_pigeonPrefix_le n ⟨r, hr⟩ n
      simp only [subSize_or_cons, TCFormula.subSize_neg, TCFormula.subSize_atLeast,
        List.map_nil, List.sum_nil]
      omega
    exact ⟨sC, eC.mono hsz, hmC⟩

private theorem derive_shift_row {n r t₀ K : ℕ} (hr : r < n + 1) (ht₀ : t₀ < n) (hK : K ≤ n + 1)
    (st : DepthProof (phpHypotheses n) 3)
    (hloc1 : .or [(occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩).neg,
      .lit (⟨r, hr⟩, ⟨t₀, ht₀⟩) false] ∈ st.lines)
    (hloc2 : .or [(occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩).neg,
      occ n (r + 1) hr ⟨t₀, ht₀⟩] ∈ st.lines)
    (hloc3 : .or [.lit (⟨r, hr⟩, ⟨t₀, ht₀⟩) false, occ n (r + 1) hr ⟨t₀, ht₀⟩] ∈ st.lines)
    (hmono : ∀ k ≤ n,
      .or [(TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) (t₀ + 1))).neg,
           .atLeast k (occRowFrom n (r + 1) hr (t₀ + 1))] ∈ st.lines)
    (hprev : ∀ k ≤ n,
      .or ((TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) (t₀ + 1))).neg ::
           .atLeast (k + 1) (occRowFrom n (r + 1) hr (t₀ + 1)) ::
           pigeonPrefix n ⟨r, hr⟩ (t₀ + 1)) ∈ st.lines) :
    let B := 3 * (n + 1) ^ 2 + 10
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' (K * (240 * B)) ∧
      ∀ k < K,
        .or ((TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) t₀)).neg ::
             .atLeast (k + 1) (occRowFrom n (r + 1) hr t₀) ::
             pigeonPrefix n ⟨r, hr⟩ t₀) ∈ st'.lines := by
  intro B
  let j₀ : Fin n := ⟨t₀, ht₀⟩
  let pLit : TCFormula (Fin (n + 1) × Fin n) := .lit (⟨r, hr⟩, j₀) true
  let a := occ n r (Nat.le_of_lt hr) j₀
  let b := occ n (r + 1) hr j₀
  let as := occRowFrom n r (Nat.le_of_lt hr) (t₀ + 1)
  let bs := occRowFrom n (r + 1) hr (t₀ + 1)
  let ps := pigeonPrefix n ⟨r, hr⟩ t₀
  have ha_eq : occRowFrom n r (Nat.le_of_lt hr) t₀ = a :: as := occRowFrom_cons _ ht₀
  have hb_eq : occRowFrom n (r + 1) hr t₀ = b :: bs := occRowFrom_cons _ ht₀
  have hps_eq : pigeonPrefix n ⟨r, hr⟩ (t₀ + 1) = ps ++ [pLit] := pigeonPrefix_succ _ ht₀
  have hB_ge : a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or (pLit :: ps)).subSize ≤ B :=
    subSize_occ_step_le hr ht₀ (by
      have hps : (TCFormula.or ps).subSize ≤ n + 1 := subSize_or_pigeonPrefix_le n ⟨r, hr⟩ t₀
      rw [subSize_or_cons, TCFormula.subSize_lit]
      omega)
  let P (L : List (TCFormula (Fin (n + 1) × Fin n))) (k : ℕ) : Prop :=
    .or ((TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) t₀)).neg ::
         .atLeast (k + 1) (occRowFrom n (r + 1) hr t₀) :: ps) ∈ L
  exact DepthProof.collect_lt P (fun hsub h => hsub h) (240 * B) K st fun k hk sB hsub => by
    cases k with
    | zero =>
      obtain ⟨sFin, eFin, hmFin⟩ := step_shift_zero sB (a := a) (b := b) (pLit := pLit)
        (hsub (by simpa [pLit] using hloc3)) (hsub (hmono 0 (Nat.zero_le n)))
        (hsub (hps_eq ▸ hprev 0 (Nat.zero_le n))) (TCFormula.subSize_lit _ _)
        (depth_occ_le _ _ _ _) (depth_occ_le _ _ _ _)
        (fun _ hx => depth_mem_occRowFrom hx) (fun _ hx => depth_mem_occRowFrom hx)
      refine ⟨sFin, eFin.mono (Nat.mul_le_mul_left 240 hB_ge), ?_⟩
      dsimp only [P]
      rw [ha_eq, hb_eq]
      exact hmFin
    | succ k' =>
      obtain ⟨sFin, eFin, hmFin⟩ := step_shift_succ sB k' (a := a) (b := b) (pLit := pLit)
        (hsub (by simpa [pLit] using hloc1)) (hsub hloc2) (hsub (by simpa [pLit] using hloc3))
        (hsub (hmono (k' + 1) (by omega))) (hsub (hps_eq ▸ hprev (k' + 1) (by omega)))
        (hsub (hps_eq ▸ hprev k' (by omega))) (TCFormula.subSize_lit _ _)
        (depth_occ_le _ _ _ _) (depth_occ_le _ _ _ _)
        (fun _ hx => depth_mem_occRowFrom hx) (fun _ hx => depth_mem_occRowFrom hx)
      refine ⟨sFin, eFin.mono (Nat.mul_le_mul_left 240 hB_ge), ?_⟩
      dsimp only [P]
      rw [ha_eq, hb_eq]
      exact hmFin

private theorem derive_shift_table {n r : ℕ} (hr : r < n + 1)
    (st : DepthProof (phpHypotheses n) 3)
    (hpig : .or (pigeonPrefix n ⟨r, hr⟩ n) ∈ st.lines)
    (hloc : ∀ j : Fin n,
      .or [(occ n r (Nat.le_of_lt hr) j).neg, .lit (⟨r, hr⟩, j) false] ∈ st.lines ∧
      .or [(occ n r (Nat.le_of_lt hr) j).neg, occ n (r + 1) hr j] ∈ st.lines ∧
      .or [.lit (⟨r, hr⟩, j) false, occ n (r + 1) hr j] ∈ st.lines)
    (hmono : ∀ t ≤ n, ∀ k ≤ n,
      .or [(TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) t)).neg,
           .atLeast k (occRowFrom n (r + 1) hr t)] ∈ st.lines) :
    let B := 3 * (n + 1) ^ 2 + 10
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' ((n + 1) * (n + 1) * (240 * B)) ∧
      ∀ t ≤ n, ∀ k ≤ n,
        .or ((TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) t)).neg ::
             .atLeast (k + 1) (occRowFrom n (r + 1) hr t) ::
             pigeonPrefix n ⟨r, hr⟩ t) ∈ st'.lines := by
  intro B
  let Row (L : List (TCFormula (Fin (n + 1) × Fin n))) (t : ℕ) : Prop :=
    ∀ k ≤ n,
      .or ((TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) t)).neg ::
           .atLeast (k + 1) (occRowFrom n (r + 1) hr t) ::
           pigeonPrefix n ⟨r, hr⟩ t) ∈ L
  have hbase : ∃ s0 : DepthProof (phpHypotheses n) 3,
      st.Extends s0 ((n + 1) * (240 * B)) ∧ Row s0.lines n := by
    obtain ⟨s0, e0, h0⟩ := derive_shift_base_row hr (n + 1) st hpig
    have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
    have hnn : n ≤ n * n := Nat.le_mul_self n
    have hB : n + 5 ≤ 240 * B := by
      dsimp only [B]
      omega
    refine ⟨s0, e0.mono (Nat.mul_le_mul_left (n + 1) hB), fun k hk => ?_⟩
    rw [occRowFrom_eq_nil, occRowFrom_eq_nil]
    exact h0 k (Nat.lt_succ_of_le hk)
  obtain ⟨st', e, hall⟩ := DepthProof.iterate_suffix Row
    (fun hsub h k hk => hsub (h k hk)) ((n + 1) * (240 * B)) n st hbase
    fun t₀ ht₀ s1 hsub hprev => by
      obtain ⟨hloc1, hloc2, hloc3⟩ := hloc ⟨t₀, ht₀⟩
      obtain ⟨s2, e2, h2⟩ := derive_shift_row hr ht₀ le_rfl s1
        (hsub hloc1) (hsub hloc2) (hsub hloc3)
        (fun k hk => hsub (hmono (t₀ + 1) (by omega) k hk)) hprev
      exact ⟨s2, e2, fun k hk => h2 k (Nat.lt_succ_of_le hk)⟩
  exact ⟨st', e.mono (le_of_eq (by ring)), hall⟩

/-- Inductive step `I(r) ⊢ I(r + 1)` for pigeon `r < n + 1`:
builds the shifted table
`H(r, t, k) := ¬Th_k(occRowFrom r t) ∨ Th_{k+1}(occRowFrom (r + 1) t) ∨ pigeonPrefix r t`
for `t = n, n - 1, …, 0` and `k = 0, …, n`, then cuts `H(r, 0, r)` with `I(r)`. -/
private theorem derive_level_step {n r : ℕ} (hr : r < n + 1)
    (st : DepthProof (phpHypotheses n) 3)
    (hIr : .or [.atLeast r (occRowFrom n r (Nat.le_of_lt hr) 0)] ∈ st.lines) :
    let B := 3 * (n + 1) ^ 2 + 10
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' (3 * (n + 1) * (n + 1) * (120 * B) + n * (22 * n + 80) + 20 * B) ∧
      .or [.atLeast (r + 1) (occRowFrom n (r + 1) hr 0)] ∈ st'.lines := by
  intro B
  have hhole : ∀ (i i' : Fin (n + 1)) (j : Fin n),
      i < i' → .or [.lit (i, j) false, .lit (i', j) false] ∈ phpHypotheses n :=
    fun i i' j hii' => mem_phpHypotheses.mpr (Or.inr ⟨i, i', j, hii', rfl⟩)
  obtain ⟨st1, e1, hloc⟩ := derive_row_local hhole hr st
  obtain ⟨st2, e2, hmono⟩ := derive_suffix_mono hr st1 (fun j => (hloc j).2.1)
  let pigCl := TCFormula.or (pigeonPrefix n ⟨r, hr⟩ n)
  have hpig_mem : pigCl ∈ phpHypotheses n :=
    mem_phpHypotheses.mpr (Or.inl ⟨⟨r, hr⟩, by simp [pigCl, pigeonPrefix_full]⟩)
  have hpig_dep : pigCl.depth ≤ 3 :=
    (TCFormula.depth_or_le fun _ hx => depth_mem_pigeonPrefix hx).trans (by omega)
  obtain ⟨st3, e3, hm3⟩ := st2.step_push pigCl (st2.proof.hyp hpig_mem) hpig_dep
  obtain ⟨st4, e4, h4⟩ := derive_shift_table hr st3 hm3
    (fun j =>
      let ⟨a1, a2, a3⟩ := hloc j
      ⟨e3.mem (e2.mem a1), e3.mem (e2.mem a2), e3.mem (e2.mem a3)⟩)
    (fun t ht k hk => e3.mem (hmono t ht k hk))
  have hH_final : .or [(TCFormula.atLeast r (occRowFrom n r (Nat.le_of_lt hr) 0)).neg,
      .atLeast (r + 1) (occRowFrom n (r + 1) hr 0)] ∈ st4.lines := by
    simpa [pigeonPrefix_zero] using h4 0 (Nat.zero_le n) r (Nat.le_of_lt_succ hr)
  obtain ⟨st5, e5, hm5⟩ := step_cut_sub st4
    (a := .atLeast r (occRowFrom n r (Nat.le_of_lt hr) 0))
    (target := [.atLeast (r + 1) (occRowFrom n (r + 1) hr 0)])
    (e4.mem (e3.mem (e2.mem (e1.mem hIr)))) hH_final (by simp)
    (by grind) (by grind) (by grind)
  refine ⟨st5, (((e1.trans e2).trans e3).trans e4 |>.trans e5).mono ?_, hm5⟩
  have hsz_pig : pigCl.subSize ≤ n + 1 := subSize_or_pigeonPrefix_le n ⟨r, hr⟩ n
  have hsz_a := subSize_atLeast_occRowFrom_le n r (Nat.le_of_lt hr) 0 r
  have hsz_b := subSize_or_single_atLeast_occRowFrom_le n (r + 1) hr (r + 1)
  have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
  have hprod : (n + 1) * (n + 1) * (120 * B) + (n + 1) * (n + 1) * (240 * B) =
      3 * (n + 1) * (n + 1) * (120 * B) := by ring
  have h22 : n * (22 * n + 80) = 22 * (n * n) + 80 * n := by ring
  dsimp only [B] at hsz_a hsz_b hprod ⊢
  omega

private theorem derive_atLeast_nil_neg_all (n K : ℕ) (st : DepthProof (phpHypotheses n) 3) :
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' (K * 2) ∧
      ∀ k, 0 < k → k < K → .or [(TCFormula.atLeast k []).neg] ∈ st'.lines := by
  let P (L : List (TCFormula (Fin (n + 1) × Fin n))) (k : ℕ) : Prop :=
    0 < k → .or [(TCFormula.atLeast k []).neg] ∈ L
  obtain ⟨st', e, h⟩ := DepthProof.collect_lt P
    (fun hsub h hk => hsub (h hk)) 2 K st fun k _ sB _ => by
      cases k with
      | zero => exact ⟨sB, (DepthProof.Extends.refl sB).mono (by omega), fun h => by omega⟩
      | succ k' =>
        obtain ⟨sC, eC, hmC⟩ := step_atLeastNil sB k'
        exact ⟨sC, eC, fun _ => hmC⟩
  exact ⟨st', e, fun k hk1 hk2 => h k hk2 hk1⟩

private theorem derive_top_contradiction_row {n len K : ℕ} (hlen : len + 1 ≤ n) (hK : K ≤ n + 2)
    (st : DepthProof (phpHypotheses n) 3)
    (hprev : ∀ k, len < k → k ≤ n + 1 →
      .or [(TCFormula.atLeast k (occRowFrom n (n + 1) le_rfl (n - len))).neg] ∈ st.lines) :
    let B := 3 * (n + 1) ^ 2 + 10
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' (K * (24 * B)) ∧
      ∀ k, len + 1 < k → k < K →
        .or [(TCFormula.atLeast k (occRowFrom n (n + 1) le_rfl (n - (len + 1)))).neg] ∈
          st'.lines := by
  intro B
  let t₀ := n - (len + 1)
  have ht₀ : t₀ < n := by omega
  have ht₀_succ : t₀ + 1 = n - len := by omega
  let a := occ n (n + 1) le_rfl ⟨t₀, ht₀⟩
  let as := occRowFrom n (n + 1) le_rfl (t₀ + 1)
  have ha_eq : occRowFrom n (n + 1) le_rfl t₀ = a :: as := occRowFrom_cons _ ht₀
  have hsz_aas : (TCFormula.or (a :: as)).subSize ≤ B := by
    rw [← ha_eq]
    simpa only [subSize_atLeast_eq_or] using subSize_atLeast_occRowFrom_le n (n + 1) le_rfl t₀ 0
  let P (L : List (TCFormula (Fin (n + 1) × Fin n))) (k : ℕ) : Prop :=
    len + 1 < k → .or [(TCFormula.atLeast k (occRowFrom n (n + 1) le_rfl t₀)).neg] ∈ L
  obtain ⟨st', e, hall⟩ := DepthProof.collect_lt P
    (fun hsub h hk => hsub (h hk)) (24 * B) K st fun k hk sB hsub => by
      by_cases hgt : len + 1 < k
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have h_hi : .or [(TCFormula.atLeast (k' + 1) as).neg] ∈ sB.lines := by
          have hm := hprev (k' + 1) (by omega) (by omega)
          rw [← ht₀_succ] at hm
          exact hsub hm
        have h_lo : .or [(TCFormula.atLeast k' as).neg] ∈ sB.lines := by
          have hm := hprev k' (by omega) (by omega)
          rw [← ht₀_succ] at hm
          exact hsub hm
        obtain ⟨sE, eE, hmE⟩ := step_top_contradiction_cons sB k' h_hi h_lo
          (depth_occ_le _ _ _ _) (fun _ hx => depth_mem_occRowFrom hx) (by omega) hsz_aas
        refine ⟨sE, eE, fun _ => ?_⟩
        rw [ha_eq]
        exact hmE
      · exact ⟨sB, (DepthProof.Extends.refl sB).mono (by omega), fun h => absurd h hgt⟩
  exact ⟨st', e, fun k hk1 hk2 => hall k hk2 hk1⟩

/-- Derive `¬Th_{n + 1}(occRowFrom n (n + 1) le_rfl 0)` (threshold exceeds list length `n`)
in depth `≤ 3` and size `O(n^4)`. -/
private theorem derive_top_contradiction (n : ℕ) (st : DepthProof (phpHypotheses n) 3) :
    let B := 3 * (n + 1) ^ 2 + 10
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' ((n + 1) * (n + 2) * (24 * B)) ∧
      .or [(TCFormula.atLeast (n + 1) (occRowFrom n (n + 1) le_rfl 0)).neg] ∈ st'.lines := by
  intro B
  let Row (L : List (TCFormula (Fin (n + 1) × Fin n))) (t : ℕ) : Prop :=
    ∀ k, n - t < k → k ≤ n + 1 →
      .or [(TCFormula.atLeast k (occRowFrom n (n + 1) le_rfl t)).neg] ∈ L
  have hbase : ∃ s0 : DepthProof (phpHypotheses n) 3,
      st.Extends s0 ((n + 2) * (24 * B)) ∧ Row s0.lines n := by
    obtain ⟨s0, e0, h0⟩ := derive_atLeast_nil_neg_all n (n + 2) st
    have hB : 2 ≤ 24 * B := by
      dsimp only [B]
      omega
    refine ⟨s0, e0.mono (Nat.mul_le_mul_left (n + 2) hB), fun k hk1 hk2 => ?_⟩
    rw [occRowFrom_eq_nil]
    exact h0 k (by omega) (Nat.lt_succ_of_le hk2)
  obtain ⟨st', e, hall⟩ := DepthProof.iterate_suffix Row
    (fun hsub h k hk1 hk2 => hsub (h k hk1 hk2)) ((n + 2) * (24 * B)) n st hbase
    fun t₀ ht₀ s1 _ hprev => by
      let len := n - (t₀ + 1)
      have hlen : len + 1 ≤ n := by omega
      have ht₀_eq : n - len = t₀ + 1 := by omega
      have ht₀_next : n - (len + 1) = t₀ := by omega
      obtain ⟨s2, e2, h2⟩ := derive_top_contradiction_row hlen le_rfl s1
        (fun k hk1 hk2 => ht₀_eq ▸ hprev k (by omega) hk2)
      refine ⟨s2, e2, fun k hk1 hk2 => ?_⟩
      exact ht₀_next ▸ h2 k (by omega) (Nat.lt_succ_of_le hk2)
  exact ⟨st', e.mono (le_of_eq (by ring)), hall 0 (Nat.zero_le n) (n + 1) (by omega) le_rfl⟩

end PHPRefutation

/-- Explicit polynomial `O((n + 1)^5)` tree-node-count size upper bound for our depth-`3`
one-sided Tait-style `TC0Frege` refutation of `PHP^{n+1}_n`. -/
@[expose] def phpSizeBound (n : ℕ) : ℕ :=
  2000 * (n + 2) ^ 5

/-- **Constant-depth, polynomial-size one-sided Tait-style `TC0Frege` refutation of `PHP^{n+1}_n`**:
for every `n : ℕ`, `phpHypotheses n = (CNF.pigeonhole (n + 1) n).map TCFormula.ofClause` has a
`TC0Frege` refutation (ordered inputs, pushed-down negation, six one-sided threshold axiom
schemata) of **depth `≤ 3`** and total tree-node-count size (`proofSize`, treating each indexed
threshold gate as one symbol) at most `phpSizeBound n = 2000 * (n + 2) ^ 5`.

Original depth-`3` construction for this calculus, inspired by the threshold-Frege calculus and
background PHP remark in [Bonet, Pitassi, and Raz][BonetPitassiRaz2000] (§2, Definitions 2.1–2.2,
pp. 1944–1945; proof of Claim 7.41, final paragraph, p. 1964), which uses a two-sided
unordered-multiset calculus with separate negation and binary parity (`⊕_0`, `⊕_1`) connectives and
does not supply this explicit construction or its depth/size constants. -/
theorem pigeonhole_refutableInDepthAndSize (n : ℕ) :
    RefutableInDepthAndSize (phpHypotheses n) 3 (phpSizeBound n) := by
  let B := 3 * (n + 1) ^ 2 + 10
  let st0 : DepthProof (phpHypotheses n) 3 := DepthProof.empty
  obtain ⟨st1, e1, hm1⟩ := step_atLeastZero st0 (fs := occRowFrom n 0 (Nat.zero_le _) 0)
    fun _ hy => depth_mem_occRowFrom hy
  have hloop : ∀ (r : ℕ) (hr : r ≤ n + 1),
      ∃ st : DepthProof (phpHypotheses n) 3,
        st1.Extends st (r * (3 * (n + 1) * (n + 1) * (120 * B) + n * (22 * n + 80) + 20 * B)) ∧
        .or [.atLeast r (occRowFrom n r hr 0)] ∈ st.lines := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨st1, by simpa using DepthProof.Extends.refl st1, hm1⟩
    | succ r ih =>
      intro hr
      obtain ⟨stA, eA, hmA⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨stB, eB, hmB⟩ := derive_level_step hr stA hmA
      refine ⟨stB, (eA.trans eB).mono ?_, hmB⟩
      dsimp only [B]
      exact le_of_eq (by ring)
  obtain ⟨st2, e2, hm2⟩ := hloop (n + 1) le_rfl
  obtain ⟨st3, e3, hm3⟩ := derive_top_contradiction n st2
  obtain ⟨st4, e4, hm4⟩ := step_cut_sub st3
    (a := .atLeast (n + 1) (occRowFrom n (n + 1) le_rfl 0)) (target := [])
    (e3.mem hm2) hm3 (by simp)
    (fun x hx => Or.inl (List.mem_singleton.mp hx))
    (fun x hx => Or.inl (List.mem_singleton.mp hx))
    (fun _ hx => by cases hx)
  refine ⟨st4.lines, st4.proof, hm4, st4.depth_le, ?_⟩
  have htot := (((e1.trans e2).trans e3).trans e4).size_le
  have hsz0 : proofSize st0.lines = 0 := rfl
  have hsz_i0 := subSize_or_single_atLeast_occRowFrom_le n 0 (Nat.zero_le _) 0
  have hsz_top := subSize_atLeast_occRowFrom_le n (n + 1) le_rfl 0 (n + 1)
  have hsz_nil : (TCFormula.or ([] : List (TCFormula (Fin (n + 1) × Fin n)))).subSize = 1 :=
    subSize_or_nil
  have hbound :
      B + (n + 1) * (3 * (n + 1) * (n + 1) * (120 * B) + n * (22 * n + 80) + 20 * B) +
        (n + 1) * (n + 2) * (24 * B) + (2 * B + 5) ≤ phpSizeBound n := by
    dsimp only [phpSizeBound, B]
    have h1 : (n + 2) ^ 5 = n ^ 5 + 10 * n ^ 4 + 40 * n ^ 3 + 80 * n ^ 2 + 80 * n + 32 := by ring
    have h2 :
        (3 * (n + 1) ^ 2 + 10) +
          (n + 1) * (3 * (n + 1) * (n + 1) * (120 * (3 * (n + 1) ^ 2 + 10)) +
            n * (22 * n + 80) + 20 * (3 * (n + 1) ^ 2 + 10)) +
          (n + 1) * (n + 2) * (24 * (3 * (n + 1) ^ 2 + 10)) +
          (2 * (3 * (n + 1) ^ 2 + 10) + 5)
        = 1080 * n ^ 5 + 5472 * n ^ 4 + 14842 * n ^ 3 + 22779 * n ^ 2 + 17902 * n + 5608 := by
      ring
    rw [h1, h2]
    omega
  rw [hsz0, hsz_nil] at htot
  dsimp only [B] at htot hsz_i0 hsz_top hbound
  omega

/-- `phpSizeBound` is polynomially bounded. -/
theorem polynomiallyBounded_phpSizeBound : Cslib.PolynomiallyBounded phpSizeBound := by
  rw [Cslib.polynomiallyBounded_iff_le]
  refine ⟨2000 * 2 ^ 5, 5, fun n => ?_⟩
  simp only [phpSizeBound]
  have h : n + 2 ≤ 2 * (n + 1) := by omega
  calc 2000 * (n + 2) ^ 5
      ≤ 2000 * (2 * (n + 1)) ^ 5 := Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left h 5)
    _ = 2000 * 2 ^ 5 * (n + 1) ^ 5 := by ring

/-- **Unconditional stretched-exponential separation between depth-`3` one-sided Tait-style
`TC0Frege` and bounded-depth `PHP.DMFrege` on `PHP^{n+1}_n`**: for every fixed `DMFrege` depth `d`
and every `n : ℕ`, `PHP^{n+1}_n` has a depth-`3` `TC0Frege` refutation of tree-node-count size at
most `phpSizeBound n = 2000 * (n + 2) ^ 5` (counting each indexed threshold gate as a single
symbol), while every depth-`d` unbounded-fan-in `PHP.DMFrege` refutation of the exact same
`PHP^{n+1}_n` clauses has tree-node-count size at least `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 64)` (which
exceeds `1` and grows stretched-exponentially once `n ≥ 64 ^ (2 * 4 ^ d)`).

Combines our original depth-`3` construction `pigeonhole_refutableInDepthAndSize` (inspired by
[Bonet, Pitassi, and Raz][BonetPitassiRaz2000], §2 Defs. 2.1–2.2 and the final paragraph of the
proof of Claim 7.41, p. 1964) directly with the existing Lean `PHP.DMFrege` lower bound
`PHP.DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation` in `BoundedDepthPHP.lean` (whose
background sources [Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993] and
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] use different proof systems, PHP variants,
and depth/size conventions). -/
theorem stretchedExponential_separation_from_DMFrege (d n : ℕ) :
    RefutableInDepthAndSize (phpHypotheses n) 3 (phpSizeBound n) ∧
    ∀ L : List (DMFormula (Fin (n + 1) × Fin n)),
      PHP.DMFrege.IsProof ((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause) L →
      .or [] ∈ L →
      (∀ f ∈ L, f.depth ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 64) ≤ PHP.DMFrege.proofSize L :=
  ⟨pigeonhole_refutableInDepthAndSize n, fun _ hproof href hdepth =>
    PHP.DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation hproof href hdepth⟩

/-- **Bounded-depth `PHP.DMFrege` does not polynomially simulate depth-`3` one-sided Tait-style
`TC0Frege` on `PHP^{n+1}_n`**: for every fixed `DMFrege` depth `d`, no polynomially bounded
function `f` maps the tree-node-count size (treating each indexed threshold gate as one symbol) of
a depth-`3` `TC0Frege` refutation of `PHP^{n+1}_n` to an upper bound on depth-`d` `PHP.DMFrege`
refutation size. Directly combines `pigeonhole_refutableInDepthAndSize` with
`PHP.DMFrege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation` in `BoundedDepthPHP.lean`. -/
theorem not_exists_polynomiallyBounded_dmFrege_simulates_pigeonhole (d : ℕ) :
    ¬ ∃ f : ℕ → ℕ, Cslib.PolynomiallyBounded f ∧
      ∀ n, ∀ s, RefutableInDepthAndSize (phpHypotheses n) 3 s →
        ∃ L : List (DMFormula (Fin (n + 1) × Fin n)),
          PHP.DMFrege.IsProof ((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause) L ∧
          .or [] ∈ L ∧ (∀ g ∈ L, g.depth ≤ d) ∧ PHP.DMFrege.proofSize L ≤ f s := by
  rintro ⟨f, hf, hsim⟩
  obtain ⟨c, k, hfk⟩ := Cslib.polynomiallyBounded_iff_le.mp hf
  let e : ℕ := 6 * k + 1
  obtain ⟨n₀, hn₀⟩ := PHP.DMFrege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation d e
  let N : ℕ := max n₀ (c + 64002)
  obtain ⟨L, hL, href, hdep, hsz⟩ := hsim N (phpSizeBound N) (pigeonhole_refutableInDepthAndSize N)
  have hlb : N ^ e < PHP.DMFrege.proofSize L := hn₀ N (le_max_left _ _) L hL href hdep
  have hNc : c + 64002 ≤ N := le_max_right _ _
  have hpb : phpSizeBound N + 1 ≤ N ^ 6 := by
    have hN2 : N + 2 ≤ 2 * N := by omega
    have hN5 : 1 ≤ N ^ 5 := Nat.one_le_pow 5 N (by omega)
    calc phpSizeBound N + 1
        = 2000 * (N + 2) ^ 5 + 1 := rfl
      _ ≤ 2000 * (2 * N) ^ 5 + 1 := by
        have := Nat.pow_le_pow_left hN2 5
        omega
      _ = 64000 * N ^ 5 + 1 := by ring
      _ ≤ 64001 * N ^ 5 := by omega
      _ ≤ N * N ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = N ^ 6 := by ring
  have hub : f (phpSizeBound N) ≤ N ^ e := by
    calc f (phpSizeBound N)
        ≤ c * (phpSizeBound N + 1) ^ k := hfk (phpSizeBound N)
      _ ≤ N * (N ^ 6) ^ k := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hpb k)
      _ = N ^ e := by rw [← pow_mul, ← pow_succ']
  omega

end TC0Frege

end Cslib.Logic.PL
