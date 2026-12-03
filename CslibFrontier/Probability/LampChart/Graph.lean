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
public import Mathlib.Tactic.DeriveFintype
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
* `Cslib.Probability.LampChart.cost_add_chain_word`: adding a nonzero word at a lamp costs
  `cl` when the chart records that word's typical reports.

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
@[ext] structure State (n : ℕ) (r : ℕ → ℕ) (ι : Type) (P M : ℕ) where
  /-- The word displayed at each lamp. -/
  lamps : Fin M → Batch n r 0
  /-- The layout chosen at each stage. -/
  chart : Fin P → ι
  /-- The bit strings recorded at each stage. -/
  reports : Reports r P
  deriving DecidableEq, Fintype

variable (σ : ∀ a, Batch n r a → Batch n r (a + 1)) (rep : ∀ a, ι → Batch n r a → Fin (r a) → Bool)

/-- The *list* of a chart and reports: the words whose successive batches give these reports. -/
@[expose] def list (θ : Fin P → ι) (h : Reports r P) : Finset (Batch n r 0) :=
  univ.filter fun w => ∀ a : Fin P, rep a (θ a) (HashChain.chain σ w a) = h a

/-- A word belongs to the list determined by its own chain reports. -/
theorem mem_list_chain (θ : Fin P → ι) (x : Batch n r 0) :
    x ∈ list σ rep θ (fun a => rep a (θ a) (HashChain.chain σ x a)) := by simp [list]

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
  u ≠ v ∧ (u.lamps = v.lamps ∨
    (u.chart = v.chart ∧ u.reports = v.reports ∧ ∃ j, OneLamp j u.lamps v.lamps))

section Cost

variable (σ rep)
  (typ : ∀ a, ι → (Fin (r a) → Bool) → Prop)
  (cf cb cS cl : ℝ)

/-- A lamp move whose increment or inverse lies in the list of its typical reports. -/
@[expose] def ListedMove (u v : State n r ι P M) : Prop :=
  u.chart = v.chart ∧ u.reports = v.reports ∧ Typical typ u.chart u.reports ∧
    ∃ j, OneLamp j u.lamps v.lamps ∧
      (v.lamps j - u.lamps j ∈ list σ rep u.chart u.reports ∨
        u.lamps j - v.lamps j ∈ list σ rep u.chart u.reports)

open Classical in
/-- **The cost** of a pair of states: `cf` for one report bit, `cb` inside one batch, `cS` for
other changes of the chart and reports or of one lamp, and `cl` for a lamp increment from the
list of typical reports. -/
@[expose] noncomputable def cost (u v : State n r ι P M) : ℝ :=
  if u.lamps = v.lamps then
    (if OneBit u.chart v.chart u.reports v.reports then cf
      else if ∃ a, AgreeOff a u.chart v.chart u.reports v.reports then cb else cS)
  else if ListedMove σ rep typ u v then cl else cS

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
  obtain ⟨hne, h | ⟨hθ, hr, j, hj⟩⟩ := H
  · exact ⟨Ne.symm hne, Or.inl h.symm⟩
  · exact ⟨Ne.symm hne, Or.inr ⟨hθ.symm, hr.symm, j, oneLamp_symm hj⟩⟩

theorem adj_irrefl (u : State n r ι P M) : ¬Adj u u := fun h => h.1 rfl

section CostLemmas

variable {typ : ∀ a, ι → (Fin (r a) → Bool) → Prop}
  {cf cb cS cl : ℝ}

private theorem listedMove_symm {u v : State n r ι P M} (h : ListedMove σ rep typ u v) :
    ListedMove σ rep typ v u := by
  obtain ⟨hθ, hr, ht, j, hj, hl⟩ := h
  exact ⟨hθ.symm, hr.symm, hθ ▸ hr ▸ ht, j, oneLamp_symm hj, hθ ▸ hr ▸ hl.symm⟩

theorem cost_symm (u v : State n r ι P M) :
    cost σ rep typ cf cb cS cl u v = cost σ rep typ cf cb cS cl v u := by
  classical
  unfold cost
  by_cases hg : u.lamps = v.lamps
  · have h₁ : OneBit u.chart v.chart u.reports v.reports ↔
        OneBit v.chart u.chart v.reports u.reports :=
      ⟨oneBit_symm, oneBit_symm⟩
    have h₂ : (∃ a, AgreeOff a u.chart v.chart u.reports v.reports) ↔
        ∃ a, AgreeOff a v.chart u.chart v.reports u.reports :=
      exists_congr fun _ => ⟨agreeOff_symm, agreeOff_symm⟩
    simp only [hg, ↓reduceIte, h₁, h₂]
  · have hl : ListedMove σ rep typ u v ↔ ListedMove σ rep typ v u :=
        ⟨listedMove_symm, listedMove_symm⟩
    simp only [hg, Ne.symm hg, ↓reduceIte, hl]

end CostLemmas

/-! ### Connectivity -/

/-- The array taking the first `k` lamps from `g'` and the others from `g`. -/
private def mixArr (k : ℕ) (g g' : Fin M → Batch n r 0) : Fin M → Batch n r 0 :=
  fun i => if (i : ℕ) < k then g' i else g i

private theorem reflTransGen_mixArr (θ : Fin P → ι) (h : Reports r P) (g g' : Fin M → Batch n r 0) :
    ∀ k, Relation.ReflTransGen (Adj (n := n) (r := r) (ι := ι) (P := P) (M := M))
      ⟨g, θ, h⟩ ⟨mixArr k g g', θ, h⟩ := by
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
      refine ih.tail ⟨fun h => he (congrArg State.lamps h),
        Or.inr ⟨rfl, rfl, ⟨k, hk⟩, fun i hi => ?_⟩⟩
      have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
      simp only [mixArr]
      split_ifs <;> first | rfl | omega

/-- **The graph is connected.** -/
theorem reflTransGen_adj (u v : State n r ι P M) : Relation.ReflTransGen Adj u v := by
  let mid : State n r ι P M := { u with lamps := v.lamps }
  have h₁ : Relation.ReflTransGen Adj u mid := by
    have hM : mixArr M u.lamps v.lamps = v.lamps := funext fun i => by simp [mixArr, i.isLt]
    simpa only [hM, mid] using reflTransGen_mixArr u.chart u.reports u.lamps v.lamps M
  by_cases h : mid = v
  · rwa [← h]
  · exact h₁.tail ⟨h, Or.inl rfl⟩

/-- The reference state of an array: a fixed chart and the zero reports. -/
@[expose] def ref (θ₀ : Fin P → ι) (g : Fin M → Batch n r 0) : State n r ι P M :=
  ⟨g, θ₀, fun _ _ => false⟩

/-! ### The costs of the moves -/

section Moves

variable {typ : ∀ a, ι → (Fin (r a) → Bool) → Prop}
  {cf cb cS cl : ℝ}

/-- Every pair of states has cost at most the largest move cost `cS`. -/
theorem cost_le_cS (hfS : cf ≤ cS) (hbS : cb ≤ cS) (hlS : cl ≤ cS) (u v : State n r ι P M) :
    cost σ rep typ cf cb cS cl u v ≤ cS := by
  unfold cost
  split_ifs <;> first | assumption | rfl

/-- Resetting a state to the reference chart never incurs a lamp-increment cost. -/
theorem cost_ref_le (hfS : cf ≤ cS) (hbS : cb ≤ cS) (θ₀ : Fin P → ι) (u : State n r ι P M) :
    cost σ rep typ cf cb cS cl u (ref θ₀ u.lamps) ≤ cS := by
  unfold cost
  rw [ite_eq_left (show u.lamps = (ref θ₀ u.lamps).lamps from rfl)]
  split_ifs <;> first | assumption | rfl

/-- A change inside the batch `a` costs at most `cb`. -/
theorem cost_le_cb_of_agreeOff (hfb : cf ≤ cb) {u v : State n r ι P M} (h : u.lamps = v.lamps)
    {a : Fin P} (ha : AgreeOff a u.chart v.chart u.reports v.reports) :
    cost σ rep typ cf cb cS cl u v ≤ cb := by
  unfold cost
  simp only [h, ↓reduceIte, show ∃ a, AgreeOff a u.chart v.chart u.reports v.reports from ⟨a, ha⟩]
  split_ifs <;> linarith

/-- A single report bit costs `cf`. -/
theorem cost_of_oneBit {u v : State n r ι P M} (h : u.lamps = v.lamps)
    (hb : OneBit u.chart v.chart u.reports v.reports) : cost σ rep typ cf cb cS cl u v = cf := by
  unfold cost
  simp only [h, hb, ↓reduceIte]

/-- A listed increment or its inverse costs `cl` when the lamp arrays differ. -/
theorem cost_of_list {u v : State n r ι P M} (h : u.lamps ≠ v.lamps)
    (hl : ListedMove σ rep typ u v) : cost σ rep typ cf cb cS cl u v = cl := by simp [cost, h, hl]

/-- Adding a nonzero word to one lamp costs `cl` under its own typical chain reports. -/
theorem cost_add_chain_word [NeZero n] (g : Fin M → Batch n r 0) (θ : Fin P → ι) (j : Fin M)
    (x : Batch n r 0) (hx : x ≠ 0)
    (ht : ∀ a : Fin P, typ a (θ a) (rep a (θ a) (HashChain.chain σ x a))) :
    let h : Reports r P := fun a => rep a (θ a) (HashChain.chain σ x a)
    cost σ rep typ cf cb cS cl (M := M) ⟨g, θ, h⟩ ⟨Function.update g j (g j + x), θ, h⟩ = cl := by
  apply cost_of_list
  · intro he
    exact hx (by simpa using (congrFun he j).symm)
  · refine ⟨rfl, rfl, ht, j, (fun i hi => (Function.update_of_ne hi _ _).symm), Or.inl ?_⟩
    simpa using mem_list_chain σ rep θ x

/-- **The costs of the edges lie in `[1, cS]`** when `1 ≤ cf ≤ cb ≤ cS` and `1 ≤ cl ≤ cS`. -/
theorem one_le_cost_le (h1f : 1 ≤ cf) (hfb : cf ≤ cb) (hbS : cb ≤ cS) (h1l : 1 ≤ cl)
    (hlS : cl ≤ cS) (u v : State n r ι P M) :
    1 ≤ cost σ rep typ cf cb cS cl u v ∧ cost σ rep typ cf cb cS cl u v ≤ cS := by
  constructor
  · unfold cost
    split_ifs <;> linarith
  · exact cost_le_cS (hfb.trans hbS) hbS hlS u v

end Moves

end Cslib.Probability.LampChart
