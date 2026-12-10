/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.BranchingProgram.PaddedEpochColoring
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Padded-Product Hypergraph Two-Coloring and Base-Optimal Decompositions

Ordinary-`import` client checks (no `import all`, zero exported declarations, zero `native_decide`,
zero `sorry`) covering:
* Concrete mixed-degree hypergraph witness exercising `exists_padded_twoColoring_min_ge`;
* Concrete `K_{32}^{(2)}` falsification check (`496` edges, optimal `min |A_U| |B_U| = 120 < 124 =
  496 / 4`, with explicit attainment at `|U| = 16` and admissibility `completeHypergraph_deg_le`);
* Concrete syntactic read-`1` NBP witness at `m = 128` (`64 * 1^2 * 2^1 ≤ 128 < 256`) exercising
  `NBP.exists_balancedRectangle_cover_of_isReadK_two_pow`;
* Non-vacuity and nontrivial-regime check at `k = 1, m = 120` (`s' = 3 > 0`, prime `p ≥ 10 ^ 12 ≥
  4 * 120 ^ 4`) for `cauchyQuadForm_timeSpace_lower_bound_four_pow` (with `p ^ 2` LHS forcing
  `2 ≤ P.size`) and `exists_balancedRectangle_of_runsInTime_four_pow` on nonempty `W = {fun _ => 0}`
  retaining `0 < R.toSet.ncard` and full `blockRank = 3`;
* Concrete nonempty-`W` witness at `k = 1, m = 128` (`s' = 3`) exercising
  `exists_balancedRectangle_of_runsInTime_two_pow` and retaining `0 < R.toSet.ncard`;
* Nontrivial-regime check at `k = 1, m = 5280` (`L = 128`, `5280 / 40 = 132 > 131`) for
  `cauchyQuadForm_timeSpace_space_lower_bound_two_pow` verifying joint satisfiability of all 5
  numeric hypotheses and forcing `1 ≤ S` and `1 ≤ Nat.log 2 P.size`;
* Concrete `BranchingProgram (Fin 1) (ZMod 5)` witness computing `quadFormZMod (cauchyMatrix 5 1)`
  and nontrivial-regime corollary at `m = 2 ^ 25` (`25 * m > 23 * m`, ruling out `P.size ≤ 1` /
  `Nat.log 2 P.size = 0`) for `cauchyQuadForm_timeSpace_sharp_log_lower_bound`;
* Standard-axiom `#guard_msgs (whitespace := lax) in #print axioms` checks for all 11 public
  theorems (`propext`, `Classical.choice`, `Quot.sound` only).
-/

open Finset Matrix Cslib.BranchingPrograms

/-- Concrete mixed-degree hypergraph (`d ∈ {1, 2}` on `L = 4` epochs, `V = Fin 4`, `d_max = 2`)
exercising `exists_padded_twoColoring_min_ge` with a positive ceiling bound. -/
example :
    let E : Fin 4 → Finset (Fin 4) := ![{0}, {1}, {2, 3}, {0, 3}]
    ∃ U : Finset (Fin 4),
      let A := (univ : Finset (Fin 4)).filter fun i => E i ⊆ U
      let B := (univ : Finset (Fin 4)).filter fun i => Disjoint (E i) U
      Disjoint A B ∧ 1 ≤ min A.card B.card := by
  intro E
  have hpos : ∀ i ∈ (univ : Finset (Fin 4)), 1 ≤ (E i).card := by decide
  have hle : ∀ i ∈ (univ : Finset (Fin 4)), (E i).card ≤ 2 := by decide
  obtain ⟨U, hdisj, hmin⟩ := exists_padded_twoColoring_min_ge (univ : Finset (Fin 4)) E hpos hle
  have hdp :
      1 ≤ ((((univ : Finset (Fin 4)) ×ˢ (univ : Finset (Fin 4))).filter
          fun p => Disjoint (E p.1) (E p.2)).card +
        2 * (univ : Finset (Fin 4)).card * 2 ^ 2 - 1) /
        (2 * (univ : Finset (Fin 4)).card * 2 ^ 2) := by
    decide
  exact ⟨U, hdisj, hdp.trans hmin⟩

/-- Concrete `K_{32}^{(2)}` falsification check (`m = C(32, 2) = 496`): every coloring
`U : Finset (Fin 32)` satisfies `min |A_U| |B_U| ≤ 120 < 124 = 496 / 4` (ruling out any base `< 2`
in `k`-uniform two-coloring), `U₀ = {i < 16}` attains `min |A_{U₀}| |B_{U₀}| = 120`, and every
coordinate lies in at most `496 / 8 = 62` edges (`completeHypergraph_deg_le`). -/
example :
    Nat.choose 32 2 = 496 ∧
    Nat.choose 16 2 = 120 ∧
    120 < 496 / 4 ∧
    (∀ U : Finset (Fin 32),
      let V := (univ : Finset (Fin 32)).powersetCard 2
      let A := V.filter fun e => e ⊆ U
      let B := V.filter fun e => Disjoint e U
      min A.card B.card ≤ 120 ∧ 4 * min A.card B.card < 496) ∧
    (let V := (univ : Finset (Fin 32)).powersetCard 2
      let U₀ : Finset (Fin 32) := univ.filter fun i => i.val < 16
      min (V.filter fun e => e ⊆ U₀).card (V.filter fun e => Disjoint e U₀).card = 120) ∧
    (∀ a : Fin 32,
      #{e ∈ (univ : Finset (Fin 32)).powersetCard 2 | a ∈ e} ≤ 496 / (4 * 2)) := by
  have h32 : Nat.choose 32 2 = 496 := by decide
  have h16 : Nat.choose 16 2 = 120 := by decide
  refine ⟨h32, h16, by decide, ?_, ?_, ?_⟩
  · intro U
    have hle := completeHypergraph_min_le_two_pow 32 2 U
    have hlt := completeHypergraph_min_lt_two_pow (L := 32) (k := 2) (by decide) (by decide) U
    simpa only [show (32 : ℕ) / 2 = 16 by decide, h16, h32, show (2 : ℕ) ^ 2 = 4 by decide]
      using And.intro hle.1 hlt
  · dsimp only
    let U₀ : Finset (Fin 32) := univ.filter fun i => i.val < 16
    have hU₀_card : U₀.card = 16 := by decide
    have hA : (((univ : Finset (Fin 32)).powersetCard 2).filter fun e => e ⊆ U₀) =
        U₀.powersetCard 2 := by
      ext e
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      exact and_comm
    have hB : (((univ : Finset (Fin 32)).powersetCard 2).filter fun e => Disjoint e U₀) =
        U₀ᶜ.powersetCard 2 := by
      ext e
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and,
        subset_compl_iff_disjoint_right]
      exact and_comm
    rw [hA, hB, card_powersetCard, card_powersetCard, card_compl, Fintype.card_fin, hU₀_card]
    simp [h16]
  · intro a
    simpa only [h32] using completeHypergraph_deg_le (L := 32) (k := 2) (by decide) (by decide) a

/-- Concrete syntactic read-`1` NBP witness at `m = 128` (`64 * 1 ^ 2 * 2 ^ 1 = 128 ≤ m < 256`):
`NBP.exists_balancedRectangle_cover_of_isReadK_two_pow` already applies (below `ReadK.lean`'s
`m ≥ 256` threshold) and yields a cover of length `≤ 16` by width-`4` balanced rectangles. -/
example :
    let P : NBP (Fin 128) Bool 2 :=
      NBP.target.node [⟨0, some (⟨0, by decide⟩, true)⟩]
    ∃ cover : List (BalancedRectangle 128 Bool 4),
      cover.length ≤ 16 ∧
      (∀ R ∈ cover, R.toSet ⊆ {x | P.Accepts x}) ∧
      (∀ x, P.Accepts x → ∃ R ∈ cover, x ∈ R.toSet) := by
  intro P
  have hread : P.IsReadK 1 := by
    intro l hl i
    simp only [P, NBP.routes, NBP.tests, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Option.toList, List.map_cons, List.map_nil, List.mem_singleton] at hl
    subst hl
    exact List.count_le_length
  exact P.exists_balancedRectangle_cover_of_isReadK_two_pow (k := 1) (by decide) hread (by decide)

/-- Non-vacuity and nontrivial-regime check at `k = 1, m = 120` with an odd prime
`p ≥ 10 ^ 12 ≥ 4 * 120 ^ 4`: `cauchyQuadForm_timeSpace_lower_bound_four_pow` yields a genuinely
`p`-dependent `p ^ 2` lower bound (forcing `2 ≤ P.size`), and
`exists_balancedRectangle_of_runsInTime_four_pow` instantiated on the nonempty accepting set
`W = {fun _ => 0}` produces a `width-3` balanced rectangle with `0 < R.toSet.ncard` and
`blockRank ≥ 3` (whereas `TimeSpace.lean`'s `256 ^ k` tier yields `⌊120 / 4096⌋ = 0`). -/
example :
    ∃ p : ℕ, ∃ _ : Fact p.Prime,
      p ≠ 2 ∧ 4 * 120 ^ 4 ≤ p ∧
      120 / (10 * 4 ^ 1) = 3 ∧
      120 / (16 * 256 ^ 1) = 0 ∧
      (∀ (P : BranchingProgram (Fin 120) (ZMod p)) (T : ℕ),
        P.RunsInTime T → T ≤ 1 * 120 →
        (∀ x, P.eval x = quadFormZMod (cauchyMatrix p 120) x) →
        p ^ 2 ≤ 8 * (Nat.choose 120 3 * Nat.choose 117 3) * (P.size ^ 33 * 2 ^ 32) ∧
          2 ≤ P.size) ∧
      (let Pconst : BranchingProgram (Fin 120) (ZMod p) :=
        { size := 1
          nodes := BranchingProgram.Nodes.empty.node (.sink true)
          start := 0 }
        ∃ R : BalancedRectangle 120 (ZMod p) 3,
          R.toSet ⊆ {x | Pconst.eval x = true} ∧
          0 < R.toSet.ncard ∧
          3 ≤ (cauchyMatrix p 120 + (cauchyMatrix p 120)ᵀ).blockRank
            (↑R.left : Set (Fin 120)) (↑R.right : Set (Fin 120))) := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (10 ^ 12)
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p ≠ 2 := by omega
  have hmp4 : 4 * 120 ^ 4 ≤ p := by omega
  have hmp2 : 2 * 120 ≤ p := by omega
  refine ⟨p, ⟨hp⟩, hp_odd, hmp4, by decide, by decide, ?_, ?_⟩
  · intro P T hrun hT hP
    have hbd := cauchyQuadForm_timeSpace_lower_bound_four_pow (p := p) (m := 120) (T := T)
      (k := 1) hp_odd hmp2 (by decide) (by decide) P hrun hT hP
    have hbd' : p ^ 2 ≤ 8 * (Nat.choose 120 3 * Nat.choose 117 3) * (P.size ^ 33 * 2 ^ 32) := by
      simpa only [show 120 / (10 * 4 ^ 1) = 3 by decide, show 3 - 1 = 2 by decide,
        show 120 - 3 = 117 by decide, show 32 * 1 ^ 2 + 1 = 33 by decide,
        show 32 * 1 ^ 2 = 32 by decide] using hbd
    refine ⟨hbd', ?_⟩
    by_contra hsize
    have hle1 : P.size ≤ 1 := by omega
    have hch1 : Nat.choose 120 3 ≤ 120 ^ 3 := by
      have hfac := Nat.descFactorial_eq_factorial_mul_choose 120 3
      have hle := Nat.descFactorial_le_pow 120 3
      have hpos : 1 ≤ Nat.factorial 3 := Nat.factorial_pos 3
      exact le_trans (Nat.le_mul_of_pos_left _ hpos) (hfac ▸ hle)
    have hch2 : Nat.choose 117 3 ≤ 117 ^ 3 := by
      have hfac := Nat.descFactorial_eq_factorial_mul_choose 117 3
      have hle := Nat.descFactorial_le_pow 117 3
      have hpos : 1 ≤ Nat.factorial 3 := Nat.factorial_pos 3
      exact le_trans (Nat.le_mul_of_pos_left _ hpos) (hfac ▸ hle)
    have hp2 : (10 ^ 12) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_ge 2
    have hrhs : 8 * (Nat.choose 120 3 * Nat.choose 117 3) * (P.size ^ 33 * 2 ^ 32) ≤
        8 * (120 ^ 3 * 117 ^ 3) * (1 ^ 33 * 2 ^ 32) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.mul_le_mul hch1 hch2))
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle1 33))
    have hcmp : 8 * (120 ^ 3 * 117 ^ 3) * (1 ^ 33 * 2 ^ 32) < (10 ^ 12) ^ 2 := by norm_num
    omega
  · intro Pconst
    have hrun : Pconst.RunsInTime 120 := fun x => by
      change Pconst.nodes.evalTime x (Fin.last 0) ≤ 120
      rw [BranchingProgram.Nodes.evalTime_node_last_sink]
      decide
    have heval : ∀ x, Pconst.eval x = true := fun x => by
      change Pconst.nodes.eval x (Fin.last 0) = true
      exact BranchingProgram.Nodes.eval_node_last_sink _ _ _
    let W : Finset (Fin 120 → ZMod p) := {fun _ => 0}
    obtain ⟨R, hRsub, hRcard⟩ :=
      Pconst.exists_balancedRectangle_of_runsInTime_four_pow (T := 120) (k := 1) hrun (by decide)
        (by decide) (by decide) W (fun x _ => heval x)
    have hRpos : 0 < R.toSet.ncard := by
      rcases Nat.eq_zero_or_pos R.toSet.ncard with h0 | hpos
      · rw [h0, zero_mul, zero_mul, card_singleton] at hRcard
        exact absurd hRcard (by decide)
      · exact hpos
    obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq R.card_left
    obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq R.card_right
    have hrank : 3 ≤ (cauchyMatrix p 120 + (cauchyMatrix p 120)ᵀ).blockRank
        (↑R.left : Set (Fin 120)) (↑R.right : Set (Fin 120)) := by
      have hmono := Matrix.blockRank_mono (cauchyMatrix p 120 + (cauchyMatrix p 120)ᵀ)
        (Finset.coe_subset.mpr hA'sub) (Finset.coe_subset.mpr hB'sub)
      rwa [cauchyMatrix_blockRank_eq hp_odd hmp2 A' B' hA'card hB'card] at hmono
    exact ⟨R, hRsub, hRpos, hrank⟩

/-- Concrete nonempty-`W` witness at `k = 1, m = 128` (`s' = 128 / 40 = 3`, `L = 128`) exercising
`BranchingProgram.exists_balancedRectangle_of_runsInTime_two_pow` and deriving `0 < R.toSet.ncard`
from the retained cardinality bound. -/
example :
    128 / (5 * (1 + 3) * 2 ^ 1) = 3 ∧
    (let Pconst : BranchingProgram (Fin 128) Bool :=
      { size := 1
        nodes := BranchingProgram.Nodes.empty.node (.sink true)
        start := 0 }
      ∃ R : BalancedRectangle 128 Bool 3,
        R.toSet ⊆ {x | Pconst.eval x = true} ∧
        0 < R.toSet.ncard ∧
        1 ≤ R.toSet.ncard * (Nat.choose 128 3 * Nat.choose 125 3) * (1 ^ 129 * 2 ^ 128)) := by
  refine ⟨by decide, ?_⟩
  intro Pconst
  have hrun : Pconst.RunsInTime 128 := fun x => by
    change Pconst.nodes.evalTime x (Fin.last 0) ≤ 128
    rw [BranchingProgram.Nodes.evalTime_node_last_sink]
    decide
  have heval : ∀ x, Pconst.eval x = true := fun x => by
    change Pconst.nodes.eval x (Fin.last 0) = true
    exact BranchingProgram.Nodes.eval_node_last_sink _ _ _
  let W : Finset (Fin 128 → Bool) := {fun _ => false}
  obtain ⟨R, hRsub, hRcard⟩ :=
    Pconst.exists_balancedRectangle_of_runsInTime_two_pow (T := 128) (k := 1) hrun (by decide)
      (by decide) (by decide) W (fun x _ => heval x)
  have hRcard' :
      1 ≤ R.toSet.ncard * (Nat.choose 128 3 * Nat.choose 125 3) * (1 ^ 129 * 2 ^ 128) := by
    simpa only [W, card_singleton, show 128 / (5 * (1 + 3) * 2 ^ 1) = 3 by decide,
      show 128 - 3 = 125 by decide, show 8 * 1 ^ 2 * (1 + 3) ^ 2 + 1 = 129 by decide,
      show 8 * 1 ^ 2 * (1 + 3) ^ 2 = 128 by decide, show Pconst.size = 1 from rfl] using hRcard
  have hRpos : 0 < R.toSet.ncard := by
    rcases Nat.eq_zero_or_pos R.toSet.ncard with h0 | hpos
    · rw [h0, zero_mul, zero_mul] at hRcard'
      exact absurd hRcard' (by decide)
    · exact hpos
  exact ⟨R, hRsub, hRpos, hRcard'⟩

/-- Nontrivial-regime witness for `cauchyQuadForm_timeSpace_space_lower_bound_two_pow` at
`k = 1, m = 5280` (`L = 128`, `5280 / 40 = 132 > 131 = 129 * 0 + 131`): all 5 numeric hypotheses
(`hp_odd`, `4 * m ^ 4 ≤ p`, `1 ≤ k`, `8 * k * (k + 3) ^ 2 ≤ m`, `10 * (k + 3) * 2 ^ k ≤ m`) are
jointly satisfiable and force `1 ≤ S` (and `1 ≤ Nat.log 2 P.size`) for every `BranchingProgram`
computing `quadFormZMod (cauchyMatrix p 5280)` in time `5280`. -/
example :
    ∃ p : ℕ, ∃ _ : Fact p.Prime,
      p ≠ 2 ∧ 4 * 5280 ^ 4 ≤ p ∧ 1 ≤ 1 ∧ 8 * 1 * (1 + 3) ^ 2 ≤ 5280 ∧
      10 * (1 + 3) * 2 ^ 1 ≤ 5280 ∧
      (∀ (P : BranchingProgram (Fin 5280) (ZMod p)) (S : ℕ),
        P.RunsInTime 5280 → P.size ≤ 2 ^ S →
        (∀ x, P.eval x = quadFormZMod (cauchyMatrix p 5280) x) → 1 ≤ S) ∧
      (∀ P : BranchingProgram (Fin 5280) (ZMod p),
        P.RunsInTime 5280 →
        (∀ x, P.eval x = quadFormZMod (cauchyMatrix p 5280) x) → 1 ≤ Nat.log 2 P.size) := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (4 * 5280 ^ 4)
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p ≠ 2 := by omega
  refine ⟨p, ⟨hp⟩, hp_odd, hp_ge, by decide, by decide, by decide, ?_, ?_⟩
  · intro P S hrun hS hP
    have hbd := cauchyQuadForm_timeSpace_space_lower_bound_two_pow (p := p) (m := 5280)
      (T := 5280) (k := 1) (S := S) hp_odd hp_ge (by decide) (by decide) (by decide)
      P hrun (by decide) hS hP
    dsimp only at hbd
    omega
  · intro P hrun hP
    by_contra hlog
    have hlog0 : Nat.log 2 P.size = 0 := by omega
    have hlt : P.size < 2 ^ (Nat.log 2 P.size + 1) :=
      Nat.lt_pow_succ_log_self (by omega : 1 < 2) P.size
    rw [hlog0] at hlt
    have hS0 : P.size ≤ 2 ^ 0 := by omega
    have hbd := cauchyQuadForm_timeSpace_space_lower_bound_two_pow (p := p) (m := 5280)
      (T := 5280) (k := 1) (S := 0) hp_odd hp_ge (by decide) (by decide) (by decide)
      P hrun (by decide) hS0 hP
    dsimp only at hbd
    omega

/-- Concrete `BranchingProgram (Fin 1) (ZMod 5)` witness computing
`quadFormZMod (cauchyMatrix 5 1)` and satisfying `cauchyQuadForm_timeSpace_sharp_log_lower_bound`,
together with a nontrivial-regime corollary at `m = 2 ^ 25` (`25 * m > 23 * m`) showing the sharp
logarithmic bound beats `TimeSpace.lean`'s `11 * T + 22 * m` (`23 * m < 33 * m`) and rules out
`Nat.log 2 P.size = 0` (`P.size ≤ 1`) at time `T = m`. -/
example :
    (Fact (Nat.Prime 5) ∧
      ∃ P : BranchingProgram (Fin 1) (ZMod 5),
        5 ≠ 2 ∧ 4 * 1 ^ 4 ≤ 5 ∧ P.RunsInTime 1 ∧ P.size ≤ 2 ^ 2 ∧
        (∀ x, P.eval x = quadFormZMod (cauchyMatrix 5 1) x) ∧
        1 * Nat.log 2 (1 / (2 + 1)) ≤ 1 + 1 * (5 * Nat.log 2 (1 / 1 + 4) + 12)) ∧
    (2 ^ 25 + 2 ^ 25 * (5 * Nat.log 2 (2 ^ 25 / 2 ^ 25 + 4) + 12) < 11 * 2 ^ 25 + 22 * 2 ^ 25) ∧
    (∃ p : ℕ, ∃ _ : Fact p.Prime,
      p ≠ 2 ∧ 4 * (2 ^ 25) ^ 4 ≤ p ∧
      ∀ P : BranchingProgram (Fin (2 ^ 25)) (ZMod p),
        P.RunsInTime (2 ^ 25) →
        (∀ x, P.eval x = quadFormZMod (cauchyMatrix p (2 ^ 25)) x) →
        1 ≤ Nat.log 2 P.size ∧ 2 ≤ P.size) := by
  have hlog5 : Nat.log 2 5 = 2 := by
    rw [Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)]
    decide
  refine ⟨?_, ?_, ?_⟩
  · have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    let P : BranchingProgram (Fin 1) (ZMod 5) :=
      { nodes :=
          ((BranchingProgram.Nodes.empty.node (.sink false)).node
            (.sink true)).node
            (.branch 0 fun a => if a = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩)
        start := ⟨2, by omega⟩ }
    have hrun : P.RunsInTime 1 := fun x => by
      have hx : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
      rw [hx]
      generalize x 0 = a
      dsimp only [P]
      fin_cases a <;> exact le_rfl
    have hS : P.size ≤ 2 ^ 2 := by dsimp only [P]; omega
    have hP : ∀ x, P.eval x = quadFormZMod (cauchyMatrix 5 1) x := fun x => by
      have hx : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
      rw [hx]
      generalize x 0 = a
      have hq : quadFormZMod (cauchyMatrix 5 1) (fun _ => a) = decide (a = 0) := by
        simp [quadFormZMod, cauchyMatrix, Matrix.mulVec, dotProduct]
      rw [hq]
      dsimp only [P]
      fin_cases a <;> rfl
    exact ⟨h5, P, by decide, by decide, hrun, hS, hP,
      cauchyQuadForm_timeSpace_sharp_log_lower_bound (p := 5) (m := 1) (T := 1) (S := 2)
        (by decide) (by decide) P hrun hS hP⟩
  · rw [Nat.div_self (by norm_num : 0 < 2 ^ 25), show (1 : ℕ) + 4 = 5 by decide, hlog5]
    norm_num
  · obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (4 * (2 ^ 25) ^ 4)
    have : Fact p.Prime := ⟨hp⟩
    have hp_odd : p ≠ 2 := by
      have h4 : 2 < 4 * (2 ^ 25) ^ 4 := by norm_num
      omega
    refine ⟨p, ⟨hp⟩, hp_odd, hp_ge, fun P hrun hP => ?_⟩
    have hge2 : 2 ≤ P.size := by
      by_contra hle
      have hS0 : P.size ≤ 2 ^ 0 := by omega
      have hbd := cauchyQuadForm_timeSpace_sharp_log_lower_bound (p := p) (m := 2 ^ 25)
        (T := 2 ^ 25) (S := 0) hp_odd hp_ge P hrun hS0 hP
      rw [show (0 : ℕ) + 1 = 1 by decide, Nat.div_one, Nat.log_pow (by omega : 1 < 2),
        Nat.div_self (by norm_num : 0 < 2 ^ 25), show (1 : ℕ) + 4 = 5 by decide, hlog5] at hbd
      have h25pos : 0 < 2 ^ 25 := by norm_num
      omega
    have hlog1 : 1 ≤ Nat.log 2 P.size := by
      by_contra hlog0
      have hlt : P.size < 2 ^ (Nat.log 2 P.size + 1) :=
        Nat.lt_pow_succ_log_self (by omega : 1 < 2) P.size
      have h0 : Nat.log 2 P.size = 0 := by omega
      rw [h0] at hlt
      omega
    exact ⟨hlog1, hge2⟩

/--
info: 'Cslib.BranchingPrograms.exists_padded_twoColoring_min_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_padded_twoColoring_min_ge

/--
info: 'Cslib.BranchingPrograms.exists_balanced_disjoint_sets_of_bounded_freq_two_pow' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_balanced_disjoint_sets_of_bounded_freq_two_pow

/--
info: 'Cslib.BranchingPrograms.NBP.exists_balancedRectangle_cover_of_isReadK_two_pow' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NBP.exists_balancedRectangle_cover_of_isReadK_two_pow

/--
info: 'Cslib.BranchingPrograms.completeHypergraph_min_le_two_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms completeHypergraph_min_le_two_pow

/--
info: 'Cslib.BranchingPrograms.completeHypergraph_min_lt_two_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms completeHypergraph_min_lt_two_pow

/--
info: 'Cslib.BranchingPrograms.completeHypergraph_deg_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms completeHypergraph_deg_le

/--
info: 'Cslib.BranchingPrograms.BranchingProgram.exists_balancedRectangle_of_runsInTime_four_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BranchingProgram.exists_balancedRectangle_of_runsInTime_four_pow

/--
info: 'Cslib.BranchingPrograms.BranchingProgram.exists_balancedRectangle_of_runsInTime_two_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BranchingProgram.exists_balancedRectangle_of_runsInTime_two_pow

/--
info: 'Cslib.BranchingPrograms.cauchyQuadForm_timeSpace_lower_bound_four_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchyQuadForm_timeSpace_lower_bound_four_pow

/--
info: 'Cslib.BranchingPrograms.cauchyQuadForm_timeSpace_space_lower_bound_two_pow' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchyQuadForm_timeSpace_space_lower_bound_two_pow

/--
info: 'Cslib.BranchingPrograms.cauchyQuadForm_timeSpace_sharp_log_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchyQuadForm_timeSpace_sharp_log_lower_bound
