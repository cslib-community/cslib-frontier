/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Logics.Propositional.Resolution.ResK

/-!
# Tests for `Res(k)`, `ResS → ResK`, decision-tree bottleneck, and tree-like weak PHP lower bound

Exercises `CslibFrontier.Logics.Propositional.Resolution.ResK` as a strict `module` client with
concrete `Res(1)`/`Res(2)`/`Res(3)` derivations (including overlapping `andIntro` under
distinct-literal width `t.toFinset.card`, `∧`-elimination via `weaken`, excluded-middle `taut`
eliminating `(x₀ ∧ ¬x₀)`, the converse `Res(1) → CNF.IsProof` refutation bridge, and the
`ResSIsProof → ResK.IsProof` embedding), a concrete decision-tree bottleneck witness, and concrete
weak-PHP tree-like `Res(k)` lower bounds including the `k = 0, n = 0` boundary.
-/

public section

open Cslib.Logic.PL

namespace CslibFrontierTests.Logics.Propositional.Resolution.ResK

/-! ### Concrete `Res(1)`, `Res(2)`, and `Res(3)` derivations -/

/-- A concrete `Res(1)` refutation of the unsatisfiable 1-CNF `[x₀] ∧ [¬x₀]`. -/
theorem witness_res1_refutation :
    ResK.RefutableInSize 1 ([[((0 : Fin 1), true)], [((0 : Fin 1), false)]]) 3 := by
  let φ : CNF (Fin 1) := [[((0 : Fin 1), true)], [((0 : Fin 1), false)]]
  have h1 : ResK.IsProof 1 φ [[[(0, true)]]] :=
    ResK.IsProof.axiom_ (c := [((0 : Fin 1), true)]) ResK.IsProof.nil
      (by simp [φ]) (DNF.termWidth_map_singleton_le _)
  have h2 : ResK.IsProof 1 φ [[[(0, false)]], [[(0, true)]]] :=
    ResK.IsProof.axiom_ (c := [((0 : Fin 1), false)]) h1
      (by simp [φ]) (DNF.termWidth_map_singleton_le _)
  have h3 : ResK.IsProof 1 φ ([] :: [[[(0, false)]], [[(0, true)]]]) := by
    have hc := ResK.IsProof.cut h2
      (A := []) (B := []) (t := [((0 : Fin 1), true)])
      (by simp) (by simp [Term.negate])
    simpa using hc
  exact ⟨_, h3, by simp, by simp⟩

/-- Soundness prevents a `Res(2)` refutation of a satisfiable formula. -/
theorem witness_sound_satisfiable :
    ¬ ResK.RefutableInSize 2 ([[((0 : Fin 1), true)]]) 10 := by
  rintro ⟨ls, hpf, hbot, -⟩
  have hsat : CNF.eval (fun _ => true) ([[((0 : Fin 1), true)]] : CNF (Fin 1)) = true := by
    simp [CNF.eval, Clause.eval, Literal.eval]
  exact Bool.noConfusion (hpf.sound hsat [] hbot)

/-- A concrete `Res(2)` refutation using `andIntro` and `cut` on a 2-term `[x₀, x₁]`. -/
theorem witness_res2_andIntro_cut :
    ResK.RefutableInSize 2
      ([[((0 : Fin 2), true)], [((1 : Fin 2), true)],
        [((0 : Fin 2), false), ((1 : Fin 2), false)]]) 5 := by
  let φ : CNF (Fin 2) :=
    [[((0 : Fin 2), true)], [((1 : Fin 2), true)], [((0 : Fin 2), false), ((1 : Fin 2), false)]]
  have h1 : ResK.IsProof 2 φ [[[(0, true)]]] :=
    ResK.IsProof.axiom_ (c := [((0 : Fin 2), true)]) ResK.IsProof.nil
      (by simp [φ]) ((DNF.termWidth_map_singleton_le _).trans (by omega))
  have h2 : ResK.IsProof 2 φ [[[(1, true)]], [[(0, true)]]] :=
    ResK.IsProof.axiom_ (c := [((1 : Fin 2), true)]) h1
      (by simp [φ]) ((DNF.termWidth_map_singleton_le _).trans (by omega))
  have h3 : ResK.IsProof 2 φ
      ([[(0, false)], [(1, false)]] :: [[[(1, true)]], [[(0, true)]]]) :=
    ResK.IsProof.axiom_ (c := [((0 : Fin 2), false), ((1 : Fin 2), false)]) h2
      (by simp [φ]) ((DNF.termWidth_map_singleton_le _).trans (by omega))
  have h4 : ResK.IsProof 2 φ
      ([[(0, true), (1, true)]] ::
        [[(0, false)], [(1, false)]] :: [[[(1, true)]], [[(0, true)]]]) := by
    have ha := ResK.IsProof.andIntro h3 (A := []) (B := [])
      (t₁ := [((0 : Fin 2), true)]) (t₂ := [((1 : Fin 2), true)])
      (by simp) (by simp) (by decide)
    simpa using ha
  have h5 : ResK.IsProof 2 φ
      ([] :: [[(0, true), (1, true)]] ::
        [[(0, false)], [(1, false)]] :: [[[(1, true)]], [[(0, true)]]]) := by
    have hc := ResK.IsProof.cut h4 (A := []) (B := [])
      (t := [((0 : Fin 2), true), ((1 : Fin 2), true)])
      (by simp) (by simp [Term.negate])
    simpa using hc
  exact ⟨_, h5, by simp, by simp⟩

/-- Overlapping `andIntro` (`(x₀ ∧ x₁)` and `(x₁ ∧ x₂)` have 3 distinct literals despite raw list
length 4) and `∧`-elimination (`(x₀ ∧ x₁ ∧ x₁ ∧ x₂) ⊢ x₀`) via `weaken` in `Res(3)`. -/
theorem witness_res3_overlapping_andIntro :
    let φ : CNF (Fin 3) := [[(0, true)], [(1, true)], [(2, true)]]
    Nonempty (ResK.TreeDerivation 3 φ [[(0, true)]]) ∧
      ∃ ls, ResK.IsProof 3 φ ls ∧ [[(0, true), (1, true), (1, true), (2, true)]] ∈ ls ∧
        [[(0, true)]] ∈ ls := by
  intro φ
  let d0 : ResK.TreeDerivation 3 φ [[(0, true)]] :=
    .axiom_ (c := [(0, true)]) (by simp [φ]) (by decide)
  let d1 : ResK.TreeDerivation 3 φ [[(1, true)]] :=
    .axiom_ (c := [(1, true)]) (by simp [φ]) (by decide)
  let d2 : ResK.TreeDerivation 3 φ [[(2, true)]] :=
    .axiom_ (c := [(2, true)]) (by simp [φ]) (by decide)
  let d01 : ResK.TreeDerivation 3 φ [[(0, true), (1, true)]] :=
    .andIntro d0 d1 (by decide)
  let d12 : ResK.TreeDerivation 3 φ [[(1, true), (2, true)]] :=
    .andIntro d1 d2 (by decide)
  let d0112 : ResK.TreeDerivation 3 φ [[(0, true), (1, true), (1, true), (2, true)]] :=
    .andIntro d01 d12 (by decide)
  let dElim : ResK.TreeDerivation 3 φ [[(0, true)]] :=
    .weaken d0112 (by simp) (by decide)
  obtain ⟨ls, hls, hmem⟩ := d0112.exists_isProof
  exact ⟨⟨dElim⟩, [[(0, true)]] :: ls, hls.weaken hmem (by simp) (by decide),
    List.mem_cons_of_mem _ hmem, List.mem_cons_self⟩

/-- Eliminating a contradictory conjunction `(x₀ ∧ ¬x₀)` from `(x₀ ∧ ¬x₀) ∨ x₁` in `Res(2)` using
the excluded-middle tautology rule `taut` (`x₀ ∨ ¬x₀`) and `cut`, without `φ` mentioning `x₀`. -/
theorem witness_res2_taut_cut :
    let φ : CNF (Fin 2) := [[(1, true)]]
    Nonempty (ResK.TreeDerivation 2 φ [[(1, true)]]) ∧
      ∃ ls, ResK.IsProof 2 φ ls ∧
        [[(0, true), (0, false)], [(1, true)]] ∈ ls ∧
        [[(1, true)]] ∈ ls := by
  intro φ
  let d1 : ResK.TreeDerivation 2 φ [[(1, true)]] :=
    .axiom_ (c := [(1, true)]) (by simp [φ]) (by decide)
  let dWeak : ResK.TreeDerivation 2 φ [[(0, true), (0, false)], [(1, true)]] :=
    .weaken d1 (by simp) (by decide)
  let dTaut0 : ResK.TreeDerivation 2 φ [[(0, false)], [(0, true)]] :=
    .weaken (.taut 0 (by omega))
      (fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact ⟨[(0, true)], by simp, by simp⟩
        · exact ⟨[(0, false)], by simp, by simp⟩)
      (by decide)
  let dCut : ResK.TreeDerivation 2 φ [[(1, true)]] :=
    .cut (t := [(0, true), (0, false)]) (A := [[(1, true)]]) (B := [])
      dWeak (by simpa [Term.negate] using dTaut0)
  obtain ⟨ls, hls, hmem⟩ := dCut.exists_isProof
  exact ⟨⟨dCut⟩, _, hls.weaken hmem (by simp) (by decide),
    List.mem_cons_self, List.mem_cons_of_mem _ hmem⟩

/-- Converse `Res(1) → CNF.IsProof` refutation bridge on a `Res(1)` refutation using `taut`,
`weaken`, and `andIntro`, verifying no size increase (`φ.RefutableInSize 6`). -/
theorem witness_res1_toCNF :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    φ.RefutableInSize 6 := by
  intro φ
  have h1 : ResK.IsProof 1 φ [[[(0, true)]]] :=
    ResK.IsProof.nil.axiom_ (c := [(0, true)]) (by simp [φ]) (by decide)
  have h2 : ResK.IsProof 1 φ ([[(0, true), (0, true)]] :: [[[(0, true)]]]) := by
    have ha := h1.andIntro (A := []) (B := [])
      (t₁ := [((0 : Fin 1), true)]) (t₂ := [((0 : Fin 1), true)])
      (by simp) (by simp) (by decide)
    simpa using ha
  have h3 : ResK.IsProof 1 φ
      ([[(0, true)], [(0, false)]] :: [[(0, true), (0, true)]] :: [[[(0, true)]]]) :=
    h2.taut 0 (by omega)
  have h4 : ResK.IsProof 1 φ
      ([[(0, false)]] ::
        [[(0, true)], [(0, false)]] :: [[(0, true), (0, true)]] :: [[[(0, true)]]]) :=
    h3.axiom_ (c := [(0, false)]) (by simp [φ]) (by decide)
  have h5 : ResK.IsProof 1 φ
      ([[(0, false)], [(0, false)]] ::
        [[(0, false)]] ::
          [[(0, true)], [(0, false)]] :: [[(0, true), (0, true)]] :: [[[(0, true)]]]) :=
    h4.weaken List.mem_cons_self (by simp) (by decide)
  have h6 : ResK.IsProof 1 φ
      ([] :: [[(0, false)], [(0, false)]] ::
        [[(0, false)]] ::
          [[(0, true)], [(0, false)]] :: [[(0, true), (0, true)]] :: [[[(0, true)]]]) := by
    have hc := h5.cut (t := [(0, true), (0, true)]) (A := []) (B := [])
      (by simp) (by simp [Term.negate])
    simpa using hc
  exact ResK.RefutableInSize.toCNF ⟨_, h6, List.mem_cons_self, by simp⟩

/-- Embedding a `ResSRefutableInSize` refutation into `ResK.RefutableInSize`. -/
theorem witness_resS_toResK :
    ResK.RefutableInSize 1 ([[((0 : Fin 1), true)], [((0 : Fin 1), false)]]) 6 := by
  let φ : CNF (Fin 1) := [[((0 : Fin 1), true)], [((0 : Fin 1), false)]]
  have h1 : ResSIsProof 1 φ [[[(0, true)]]] :=
    ResSIsProof.nil.mem (c := [((0 : Fin 1), true)]) List.mem_cons_self le_rfl
  have h2 : ResSIsProof 1 φ [[[(0, false)]], [[(0, true)]]] :=
    h1.mem (c := [((0 : Fin 1), false)]) (List.mem_cons_of_mem _ List.mem_cons_self) le_rfl
  have h3 : ResSIsProof 1 φ [[], [[(0, false)]], [[(0, true)]]] := by
    have hc := h2.cut (J := [((0 : Fin 1), true)]) (D₁ := []) (D₂ := [])
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self le_rfl
    simpa using hc
  exact ResSRefutableInSize.toResK (N := 3) ⟨_, h3, List.mem_cons_self, by simp⟩

/-- Concrete witness for the decision-tree-to-narrow-resolution bottleneck on `[x₀] ∧ [¬x₀]`. -/
theorem witness_decisionTree_bottleneck :
    let φ : CNF (Fin 1) := [[((0 : Fin 1), true)], [((0 : Fin 1), false)]]
    (φ.restrictBy (fun _ => none)).RefutableInWidth 3 := by
  intro φ
  obtain ⟨ls, hpf, hbot, -⟩ := witness_res1_refutation
  have hw : ∀ c ∈ φ.restrictBy (fun _ => none), c.width ≤ 1 := by
    intro c hc
    obtain ⟨d, hd, -, rfl⟩ := CNF.mem_restrictBy.1 hc
    simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide
  have hdt : ∀ F ∈ ls, ∃ T : Cslib.DecisionTree (Fin 1) Bool,
      T.depth ≤ 1 ∧ T.Computes fun x =>
        DNF.eval (Cslib.BitString.PartialAssignment.fill (fun _ => none) x) F := by
    intro F _
    refine ⟨.node 0 (.leaf (DNF.eval (fun _ => false) F)) (.leaf (DNF.eval (fun _ => true) F)),
      by simp, fun x => ?_⟩
    have hfill : Cslib.BitString.PartialAssignment.fill (fun _ => none) x = x := by
      funext i
      rfl
    dsimp only
    rw [hfill, Cslib.DecisionTree.eval_node]
    cases hx0 : x 0
    · simp only [Bool.cond_false, Cslib.DecisionTree.eval_leaf]
      congr 1
      funext i
      rw [Fin.eq_zero i, hx0]
    · simp only [Bool.cond_true, Cslib.DecisionTree.eval_leaf]
      congr 1
      funext i
      rw [Fin.eq_zero i, hx0]
  exact ResK.exists_refutableInWidth_restrictBy_of_decisionTree hpf hbot hw hdt

/-! ### Concrete weak-PHP tree-like `Res(k)` bounds -/

/-- For weak `PHP^{2n}_n`, every tree-like `Res(2)` refutation satisfies
`3 ^ (n - 2) ≤ 2 ^ (n - 2) * d.leafCount` (with no side hypotheses). -/
theorem witness_weakPHP_res2 (n : ℕ) (d : ResK.TreeDerivation 2 (CNF.pigeonhole (2 * n) n) []) :
    3 ^ (n - 2) ≤ 2 ^ (n - 2) * d.leafCount :=
  d.pow_le_pow_mul_leafCount_pigeonhole

/-- Concrete instance for `PHP^{100}_{10}` in tree-like `Res(1)`: `512 ≤ d.leafCount`. -/
theorem witness_weakPHP_100_10 (d : ResK.TreeDerivation 1 (CNF.pigeonhole 100 10) []) :
    512 ≤ d.leafCount := by
  simpa using d.pow_le_pow_mul_leafCount_pigeonhole

/-- Non-vacuous boundary witness at `k = 0, n = 0`: `PHP^1_0` has a 1-leaf `Res(0)` refutation,
achieving equality `1 ^ 0 ≤ 0 ^ 0 * 1` in `pow_le_pow_mul_leafCount_pigeonhole`. -/
theorem witness_weakPHP_zero_boundary :
    ∃ d : ResK.TreeDerivation 0 (CNF.pigeonhole 1 0) [], d.leafCount = 1 := by
  have hmem : ([] : Clause (Fin 1 × Fin 0)) ∈ CNF.pigeonhole 1 0 :=
    CNF.mem_pigeonhole.2 (Or.inl ⟨0, rfl⟩)
  exact ⟨.axiom_ (c := []) hmem (by decide), rfl⟩

end CslibFrontierTests.Logics.Propositional.Resolution.ResK
