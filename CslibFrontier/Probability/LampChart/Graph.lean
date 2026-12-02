/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.HashChain
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The lamp graph of charts and reports

**[OpenAI2026HamiltonianPermanent, proof of Lemma 7.2, "The lamp graph and its placement"].**
Words are the first batches `Fin r₀ → Fin n`, an additive group of order `n^{r₀}`. A hash chain
`σ_a` sends each batch to the next, and a layout `ℓ` reports the batch `y` of stage `a` as
`rep a ℓ y`. A *chart* `θ` chooses a layout for each of the `P` batches. The *list* of a chart and
reports `h` is the set of words whose successive batches give exactly those reports
(`Cslib.Probability.LampChart.list`), and the reports are *typical* if every stage's report is
(`Cslib.Probability.LampChart.Typical`).

A *state* `(g, θ, h)` consists of an array `g` of `M` lamp values in the words, a chart and its
reports (`Cslib.Probability.LampChart.State`). Two distinct states are adjacent
(`Cslib.Probability.LampChart.Adj`) if

* they have the same array (any change of the chart and the reports), or
* they have the same chart and reports and their arrays differ in one lamp.

The cost of an edge (`Cslib.Probability.LampChart.cost`) bounds its squared length: `cf` for a
single report bit, `cb` for a change inside one batch (its layout and report), `cS` for any other
change of the chart and reports or of a lamp, and `cl` for a lamp increment from the list (or its
negative) when the reports are typical. In the paper `cf = log₂(1/δ)`, `cb = r`, `cS = S`,
`cl = δ S`.

## Main definitions

* `Cslib.Probability.LampChart.State`, `Cslib.Probability.LampChart.Adj`,
  `Cslib.Probability.LampChart.cost`, `Cslib.Probability.LampChart.ref`.

## Main results

* `Cslib.Probability.LampChart.adj_symm`, `Cslib.Probability.LampChart.cost_symm`: the graph is
  undirected.
* `Cslib.Probability.LampChart.reflTransGen_adj`: the graph is connected.
* `Cslib.Probability.LampChart.cost_le_cS_of_fst_eq` and
  `Cslib.Probability.LampChart.cost_le_cS_of_lamp` bound chart and lamp moves by the chart cost.
* `Cslib.Probability.LampChart.cost_le_cb_of_agreeOff` bounds a change within one batch.
* `Cslib.Probability.LampChart.cost_of_oneBit` and `Cslib.Probability.LampChart.cost_of_list`
  give the exact costs of a single report bit and a listed lamp increment.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 7.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.Probability.LampChart

variable {n : ℕ} {r : ℕ → ℕ} {ι : Type} {P M : ℕ}

/-- A batch of stage `a`: a word of `r a` letters. -/
abbrev Batch (n : ℕ) (r : ℕ → ℕ) (a : ℕ) : Type := Fin (r a) → Fin n

/-- The reports of a chart: one bit string per batch. -/
abbrev Reports (r : ℕ → ℕ) (P : ℕ) : Type := ∀ a : Fin P, Fin (r a) → Bool

/-- A state: an array of `M` lamp values in the words, a chart and its reports. -/
abbrev State (n : ℕ) (r : ℕ → ℕ) (ι : Type) (P M : ℕ) : Type :=
  (Fin M → Batch n r 0) × (Fin P → ι) × Reports r P

/-- The layout chosen at each stage of a lamp state. -/
abbrev State.chart (state : State n r ι P M) : Fin P → ι := state.2.1

/-- The bit strings recorded at each stage of a lamp state. -/
abbrev State.reports (state : State n r ι P M) : Reports r P := state.2.2

variable (σ : ∀ a, Batch n r a → Batch n r (a + 1)) (rep : ∀ a, ι → Batch n r a → Fin (r a) → Bool)

/-- The *list* of a chart and reports: the words whose successive batches give these reports. -/
@[expose] def list (θ : Fin P → ι) (h : Reports r P) : Finset (Batch n r 0) :=
  univ.filter fun w => ∀ a : Fin P, rep a (θ a) (HashChain.chain σ w a) = h a

variable {σ rep}

/-- The reports are *typical* if every stage's report is. -/
@[expose] def Typical (typ : ∀ a, ι → (Fin (r a) → Bool) → Prop) (θ : Fin P → ι)
    (h : Reports r P) : Prop :=
  ∀ a : Fin P, typ a (θ a) (h a)

/-- Two charts with reports agree outside the batch `a`. -/
@[expose] def AgreeOff (a : Fin P) (θ θ' : Fin P → ι) (h h' : Reports r P) : Prop :=
  ∀ b, b ≠ a → θ b = θ' b ∧ h b = h' b

/-- Two charts with reports differ in exactly one report bit. -/
@[expose] def OneBit (θ θ' : Fin P → ι) (h h' : Reports r P) : Prop :=
  θ = θ' ∧ ∃ a k, h' = Function.update h a (Function.update (h a) k (!h a k))

/-- Two arrays differ in at most the lamp `j`. -/
@[expose] def OneLamp (j : Fin M) (g g' : Fin M → Batch n r 0) : Prop :=
  ∀ i, i ≠ j → g i = g' i

/-- **Adjacency**: distinct states with the same array, or with the same chart and reports and
arrays differing in one lamp. -/
@[expose] def Adj (u v : State n r ι P M) : Prop :=
  u ≠ v ∧ (u.1 = v.1 ∨ (u.2 = v.2 ∧ ∃ j, OneLamp j u.1 v.1))

section Cost

variable [DecidableEq ι] (σ rep)
  (typ : ∀ a, ι → (Fin (r a) → Bool) → Prop)
  (cf cb cS cl : ℝ)

open Classical in
/-- **The cost** of a pair of states: `cf` for one report bit, `cb` inside one batch, `cS` for
other changes of the chart and reports or of one lamp, and `cl` for a lamp increment from the
list of typical reports. -/
@[expose] noncomputable def cost (u v : State n r ι P M) : ℝ :=
  if u.1 = v.1 then
    (if OneBit u.chart v.chart u.reports v.reports then cf
      else if ∃ a, AgreeOff a u.chart v.chart u.reports v.reports then cb else cS)
  else if u.2 = v.2 ∧ Typical typ u.chart u.reports ∧
      ∃ j, OneLamp j u.1 v.1 ∧ (v.1 j - u.1 j ∈ list σ rep u.chart u.reports ∨
        u.1 j - v.1 j ∈ list σ rep u.chart u.reports) then cl
  else cS

end Cost

/-! ### Symmetry -/

theorem oneBit_symm {θ θ' : Fin P → ι} {h h' : Reports r P} (H : OneBit θ θ' h h') :
    OneBit θ' θ h' h := by
  obtain ⟨rfl, a, k, rfl⟩ := H
  refine ⟨rfl, a, k, ?_⟩
  ext b i
  by_cases hb : b = a
  · subst hb
    by_cases hi : i = k
    · subst hi; simp
    · simp
  · simp [Function.update_of_ne hb]

theorem agreeOff_symm {a : Fin P} {θ θ' : Fin P → ι} {h h' : Reports r P}
    (H : AgreeOff a θ θ' h h') : AgreeOff a θ' θ h' h := fun b hb =>
  ⟨(H b hb).1.symm, (H b hb).2.symm⟩

theorem oneLamp_symm {j : Fin M} {g g' : Fin M → Batch n r 0} (H : OneLamp j g g') :
    OneLamp j g' g := fun i hi => (H i hi).symm

theorem adj_symm {u v : State n r ι P M} (H : Adj u v) : Adj v u := by
  obtain ⟨hne, h | ⟨h2, j, hj⟩⟩ := H
  · exact ⟨Ne.symm hne, Or.inl h.symm⟩
  · exact ⟨Ne.symm hne, Or.inr ⟨h2.symm, j, oneLamp_symm hj⟩⟩

theorem adj_irrefl (u : State n r ι P M) : ¬Adj u u := fun h => h.1 rfl

section CostLemmas

variable [DecidableEq ι] {typ : ∀ a, ι → (Fin (r a) → Bool) → Prop}
  {cf cb cS cl : ℝ}

theorem cost_symm (u v : State n r ι P M) :
    cost σ rep typ cf cb cS cl u v = cost σ rep typ cf cb cS cl v u := by
  classical
  unfold cost
  by_cases hg : u.1 = v.1
  · simp only [hg, ↓reduceIte]
    have h1 : OneBit u.2.1 v.2.1 u.2.2 v.2.2 ↔ OneBit v.2.1 u.2.1 v.2.2 u.2.2 :=
      ⟨oneBit_symm, oneBit_symm⟩
    have h2 : (∃ a, AgreeOff a u.2.1 v.2.1 u.2.2 v.2.2) ↔ ∃ a, AgreeOff a v.2.1 u.2.1 v.2.2 u.2.2 :=
      ⟨fun ⟨a, ha⟩ => ⟨a, agreeOff_symm ha⟩, fun ⟨a, ha⟩ => ⟨a, agreeOff_symm ha⟩⟩
    simp only [h1, h2]
  · simp only [hg, Ne.symm hg, ↓reduceIte]
    by_cases hθ : u.2 = v.2
    · have e1 : u.2.1 = v.2.1 := congrArg Prod.fst hθ
      have e2 : u.2.2 = v.2.2 := congrArg Prod.snd hθ
      have : (u.2 = v.2 ∧ Typical typ u.2.1 u.2.2 ∧ ∃ j, OneLamp j u.1 v.1 ∧
          (v.1 j - u.1 j ∈ list σ rep u.2.1 u.2.2 ∨ u.1 j - v.1 j ∈ list σ rep u.2.1 u.2.2)) ↔
          (v.2 = u.2 ∧ Typical typ v.2.1 v.2.2 ∧ ∃ j, OneLamp j v.1 u.1 ∧
          (u.1 j - v.1 j ∈ list σ rep v.2.1 v.2.2 ∨ v.1 j - u.1 j ∈ list σ rep v.2.1 v.2.2)) := by
        rw [e1, e2]
        exact ⟨fun ⟨h0, h1, j, hj, hl⟩ => ⟨h0.symm, h1, j, oneLamp_symm hj, hl.symm⟩,
          fun ⟨h0, h1, j, hj, hl⟩ => ⟨h0.symm, h1, j, oneLamp_symm hj, hl.symm⟩⟩
      simp only [this]
    · have h1 : ¬(u.2 = v.2 ∧ Typical typ u.2.1 u.2.2 ∧ ∃ j, OneLamp j u.1 v.1 ∧
          (v.1 j - u.1 j ∈ list σ rep u.2.1 u.2.2 ∨ u.1 j - v.1 j ∈ list σ rep u.2.1 u.2.2)) :=
        fun h => hθ h.1
      have h2 : ¬(v.2 = u.2 ∧ Typical typ v.2.1 v.2.2 ∧ ∃ j, OneLamp j v.1 u.1 ∧
          (u.1 j - v.1 j ∈ list σ rep v.2.1 v.2.2 ∨ v.1 j - u.1 j ∈ list σ rep v.2.1 v.2.2)) :=
        fun h => hθ h.1.symm
      simp only [h1, h2, ↓reduceIte]

end CostLemmas

/-! ### Connectivity -/

/-- The array taking the first `k` lamps from `g'` and the others from `g`. -/
private def mixArr (k : ℕ) (g g' : Fin M → Batch n r 0) : Fin M → Batch n r 0 :=
  fun i => if (i : ℕ) < k then g' i else g i

private theorem reflTransGen_mixArr (τ : (Fin P → ι) × Reports r P) (g g' : Fin M → Batch n r 0) :
    ∀ k, Relation.ReflTransGen (Adj (n := n) (r := r) (ι := ι) (P := P) (M := M))
      (g, τ) (mixArr k g g', τ) := by
  intro k
  induction k with
  | zero =>
    have : mixArr 0 g g' = g := funext fun i => by simp [mixArr]
    rw [this]
  | succ k ih =>
    by_cases he : mixArr k g g' = mixArr (k + 1) g g'
    · rw [← he]; exact ih
    · have hk : k < M := by
        by_contra hk
        apply he
        funext i
        have h1 : (i : ℕ) < k := by omega
        have h2 : (i : ℕ) < k + 1 := by omega
        simp only [mixArr, h1, h2, ↓reduceIte]
      refine ih.tail ⟨fun h => he (congrArg Prod.fst h), Or.inr ⟨rfl, ⟨k, hk⟩, fun i hi => ?_⟩⟩
      have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
      simp only [mixArr]
      by_cases h1 : (i : ℕ) < k
      · have h2 : (i : ℕ) < k + 1 := by omega
        simp only [h1, h2, ↓reduceIte]
      · have h2 : ¬(i : ℕ) < k + 1 := by omega
        simp only [h1, h2, ↓reduceIte]

/-- **The graph is connected.** -/
theorem reflTransGen_adj (u v : State n r ι P M) : Relation.ReflTransGen Adj u v := by
  have h1 : Relation.ReflTransGen Adj u (v.1, u.2) := by
    have := reflTransGen_mixArr u.2 u.1 v.1 M
    have hM : mixArr M u.1 v.1 = v.1 := funext fun i => by simp [mixArr, i.isLt]
    rwa [hM] at this
  by_cases h : u.2 = v.2
  · rwa [h] at h1
  · exact h1.tail ⟨fun e => h (by simpa using congrArg Prod.snd e), Or.inl rfl⟩

/-- The reference state of an array: a fixed chart and the zero reports. -/
@[expose] def ref (θ₀ : Fin P → ι) (g : Fin M → Batch n r 0) : State n r ι P M :=
  (g, θ₀, fun _ _ => false)

/-! ### The costs of the moves -/

section Moves

variable [DecidableEq ι] {typ : ∀ a, ι → (Fin (r a) → Bool) → Prop}
  {cf cb cS cl : ℝ}

/-- Every change of the chart and the reports costs at most `cS`. -/
theorem cost_le_cS_of_fst_eq (hfb : cf ≤ cS) (hbS : cb ≤ cS) {u v : State n r ι P M}
    (h : u.1 = v.1) : cost σ rep typ cf cb cS cl u v ≤ cS := by
  unfold cost
  simp only [h, ↓reduceIte]
  split_ifs <;> linarith

/-- A change inside the batch `a` costs at most `cb`. -/
theorem cost_le_cb_of_agreeOff (hfb : cf ≤ cb) {u v : State n r ι P M} (h : u.1 = v.1) {a : Fin P}
    (ha : AgreeOff a u.chart v.chart u.reports v.reports) :
    cost σ rep typ cf cb cS cl u v ≤ cb := by
  unfold cost
  simp only [h, ↓reduceIte, show ∃ a, AgreeOff a u.2.1 v.2.1 u.2.2 v.2.2 from ⟨a, ha⟩]
  split_ifs <;> linarith

/-- A single report bit costs `cf`. -/
theorem cost_of_oneBit {u v : State n r ι P M} (h : u.1 = v.1)
    (hb : OneBit u.chart v.chart u.reports v.reports) : cost σ rep typ cf cb cS cl u v = cf := by
  unfold cost
  simp only [h, hb, ↓reduceIte]

/-- A change of one lamp costs at most `cS`. -/
theorem cost_le_cS_of_lamp (hlS : cl ≤ cS) {u v : State n r ι P M} (h : u.1 ≠ v.1) :
    cost σ rep typ cf cb cS cl u v ≤ cS := by
  unfold cost
  simp only [h, ↓reduceIte]
  split_ifs <;> linarith

/-- An increment from the list of typical reports costs `cl`. -/
theorem cost_of_list {u v : State n r ι P M} (h : u.1 ≠ v.1) (h2 : u.2 = v.2)
    (ht : Typical typ u.chart u.reports) {j : Fin M} (hj : OneLamp j u.1 v.1)
    (hl : v.1 j - u.1 j ∈ list σ rep u.chart u.reports) : cost σ rep typ cf cb cS cl u v = cl := by
  have hc : u.2 = v.2 ∧ Typical typ u.2.1 u.2.2 ∧ ∃ j, OneLamp j u.1 v.1 ∧
      (v.1 j - u.1 j ∈ list σ rep u.2.1 u.2.2 ∨ u.1 j - v.1 j ∈ list σ rep u.2.1 u.2.2) :=
    ⟨h2, ht, j, hj, Or.inl hl⟩
  unfold cost
  simp only [h, ↓reduceIte]
  exact ite_eq_left_of_eq_true _ _ (eq_true hc)

/-- **The costs of the edges lie in `[1, cS]`** when `1 ≤ cf ≤ cb ≤ cS` and `1 ≤ cl ≤ cS`. -/
theorem one_le_cost_le (h1f : 1 ≤ cf) (hfb : cf ≤ cb) (hbS : cb ≤ cS) (h1l : 1 ≤ cl)
    (hlS : cl ≤ cS) (u v : State n r ι P M) :
    1 ≤ cost σ rep typ cf cb cS cl u v ∧ cost σ rep typ cf cb cS cl u v ≤ cS := by
  unfold cost
  split_ifs <;> constructor <;> linarith

end Moves

end Cslib.Probability.LampChart
