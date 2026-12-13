/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Basic.Calculus

/-!
# Depth-bounded `TC0Frege` proof-state combinators

This module provides the polymorphic depth-bounded proof state `DepthProof`, prefix extension
`DepthProof.Extends`, iteration combinators (`DepthProof.collect_lt`, `DepthProof.iterate_suffix`),
and constant-budget depth-`3` rule/cut/threshold-monotonicity step lemmas used to construct the
`PHP^{n+1}_n` refutation in `ThresholdFrege.Basic`.

## Main definitions

* `Cslib.Logic.PL.TC0Frege.DepthProof`: depth-bounded `TC0Frege` proof state backed by `IsProof`.
* `Cslib.Logic.PL.TC0Frege.DepthProof.Extends`: monotonic prefix extension bounding added
  `proofSize`.

## Main results

* `Cslib.Logic.PL.TC0Frege.DepthProof.collect_lt`,
  `Cslib.Logic.PL.TC0Frege.DepthProof.iterate_suffix`: generic iteration combinators for
  extending `DepthProof` states over bounded ranges and suffix tables.
* `Cslib.Logic.PL.TC0Frege.step_cut_sub`, `Cslib.Logic.PL.TC0Frege.step_atLeast_cons_mono`,
  `Cslib.Logic.PL.TC0Frege.step_shift_zero`, `Cslib.Logic.PL.TC0Frege.step_shift_succ`:
  constant-budget cut, threshold-monotonicity, and shifted-threshold step combinators.
-/

public section

namespace Cslib.Logic.PL

namespace TC0Frege

section DepthProofEngine

variable {V : Type*}

/-- Local depth-bounded `TC0Frege` proof state backed by `LineProof.Grows`. -/
structure DepthProof (Γ : List (TCFormula V)) (d : ℕ) where
  /-- Accumulated proof lines in reverse derivation order. -/
  lines : List (TCFormula V)
  /-- Proof validity certificate for `lines` from hypotheses `Γ`. -/
  proof : IsProof Γ lines
  /-- Depth bound `f.depth ≤ d` for every formula `f` in `lines`. -/
  depth_le : ∀ f ∈ lines, f.depth ≤ d

/-- Empty depth-bounded proof state. -/
@[expose] def DepthProof.empty {Γ : List (TCFormula V)} {d : ℕ} : DepthProof Γ d :=
  ⟨[], .nil, fun _ h => by cases h⟩

/-- Push one depth-bounded formula onto a `DepthProof`. -/
@[expose] def DepthProof.push {Γ : List (TCFormula V)} {d : ℕ} (st : DepthProof Γ d)
    (f : TCFormula V) (hp : IsProof Γ (f :: st.lines)) (hd : f.depth ≤ d) : DepthProof Γ d :=
  ⟨f :: st.lines, hp, fun g hg => (List.mem_cons.mp hg).elim (fun h => h ▸ hd) (st.depth_le g)⟩

/-- Monotonic prefix extension of a `DepthProof` backed by `LineProof.Grows`, bounding the added
tree-node size `proofSize t.lines ≤ proofSize s.lines + budget`. -/
structure DepthProof.Extends {Γ : List (TCFormula V)} {d : ℕ}
    (s t : DepthProof Γ d) (budget : ℕ) : Prop where
  /-- True prepended-prefix derivation growth witnessed by `LineProof.Grows`. -/
  grows : ∃ n, LineProof.Grows (rules V) {f | f ∈ Γ} s.lines t.lines n
  /-- Added tree-node size bound. -/
  size_le : proofSize t.lines ≤ proofSize s.lines + budget

/-- Inclusion of proof lines induced by `DepthProof.Extends`. -/
theorem DepthProof.Extends.subset {Γ : List (TCFormula V)} {d : ℕ}
    {s t : DepthProof Γ d} {b : ℕ} (e : s.Extends t b) : s.lines ⊆ t.lines :=
  let ⟨_, g⟩ := e.grows
  g.subset

/-- Membership transport along `DepthProof.Extends`. -/
theorem DepthProof.Extends.mem {Γ : List (TCFormula V)} {d : ℕ}
    {s t : DepthProof Γ d} {b : ℕ} (e : s.Extends t b) {f : TCFormula V}
    (hf : f ∈ s.lines) : f ∈ t.lines :=
  e.subset hf

/-- Reflexivity of `DepthProof.Extends` with zero budget. -/
theorem DepthProof.Extends.refl {Γ : List (TCFormula V)} {d : ℕ} (s : DepthProof Γ d) :
    s.Extends s 0 :=
  ⟨⟨0, LineProof.Grows.refl s.proof⟩, by omega⟩

/-- Transitivity of `DepthProof.Extends` with additive budgets. -/
theorem DepthProof.Extends.trans {Γ : List (TCFormula V)} {d : ℕ}
    {s t u : DepthProof Γ d} {b₁ b₂ : ℕ} (h₁ : s.Extends t b₁) (h₂ : t.Extends u b₂) :
    s.Extends u (b₁ + b₂) :=
  ⟨let ⟨_, g₁⟩ := h₁.grows
   let ⟨_, g₂⟩ := h₂.grows
   ⟨_, g₁.trans g₂⟩,
   by
     have := h₁.size_le
     have := h₂.size_le
     omega⟩

/-- Weakening the size budget of `DepthProof.Extends`. -/
theorem DepthProof.Extends.mono {Γ : List (TCFormula V)} {d : ℕ}
    {s t : DepthProof Γ d} {b₁ b₂ : ℕ} (h : s.Extends t b₁) (hb : b₁ ≤ b₂) : s.Extends t b₂ :=
  ⟨h.grows, h.size_le.trans (Nat.add_le_add_left hb _)⟩

/-- Pushing a single formula extends `st` with budget `f.subSize`. -/
theorem DepthProof.extends_push {Γ : List (TCFormula V)} {d : ℕ} (st : DepthProof Γ d)
    (f : TCFormula V) (hp : IsProof Γ (f :: st.lines)) (hd : f.depth ≤ d) :
    st.Extends (st.push f hp hd) f.subSize :=
  ⟨⟨1, LineProof.Grows.of_append (m₁ := [f]) hp le_rfl⟩,
    by
      simp [DepthProof.push]
      omega⟩

/-- Push one depth-bounded formula onto `st`, returning the extended proof state and
membership `f ∈ st'.lines`. -/
theorem DepthProof.step_push {Γ : List (TCFormula V)} {d : ℕ} (st : DepthProof Γ d)
    (f : TCFormula V) (hp : IsProof Γ (f :: st.lines)) (hd : f.depth ≤ d) :
    ∃ st' : DepthProof Γ d, st.Extends st' f.subSize ∧ f ∈ st'.lines :=
  ⟨st.push f hp hd, st.extends_push f hp hd, List.mem_cons_self⟩

/-- Iterate a bounded-cost step over `k = 0, …, K - 1`, accumulating a monotone property `P`. -/
theorem DepthProof.collect_lt {Γ : List (TCFormula V)} {d : ℕ}
    (P : List (TCFormula V) → ℕ → Prop)
    (hmono : ∀ {L₁ L₂ k}, L₁ ⊆ L₂ → P L₁ k → P L₂ k)
    (stepCost K : ℕ) (st : DepthProof Γ d)
    (hstep : ∀ k < K, ∀ s : DepthProof Γ d, st.lines ⊆ s.lines →
      ∃ s' : DepthProof Γ d, s.Extends s' stepCost ∧ P s'.lines k) :
    ∃ st' : DepthProof Γ d, st.Extends st' (K * stepCost) ∧ ∀ k < K, P st'.lines k := by
  induction K with
  | zero => exact ⟨st, by simpa using Extends.refl st, fun _ h => by omega⟩
  | succ K ih =>
    obtain ⟨s1, e1, h1⟩ := ih fun k hk => hstep k (Nat.lt_succ_of_lt hk)
    obtain ⟨s2, e2, h2⟩ := hstep K (Nat.lt_succ_self K) s1 e1.subset
    refine ⟨s2, (e1.trans e2).mono ?_, fun k hk => ?_⟩
    · simp only [Nat.succ_mul]
      omega
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hmono e2.subset (h1 k hlt)
      · exact h2

/-- Build a monotone suffix table `Row t` for all `t ≤ n` by stepping backward from `n`. -/
theorem DepthProof.iterate_suffix {Γ : List (TCFormula V)} {d : ℕ}
    (Row : List (TCFormula V) → ℕ → Prop)
    (hmono : ∀ {L₁ L₂ t}, L₁ ⊆ L₂ → Row L₁ t → Row L₂ t)
    (rowCost n : ℕ) (st : DepthProof Γ d)
    (hbase : ∃ s0 : DepthProof Γ d, st.Extends s0 rowCost ∧ Row s0.lines n)
    (hstep : ∀ t₀ < n, ∀ s1 : DepthProof Γ d,
      st.lines ⊆ s1.lines → Row s1.lines (t₀ + 1) →
      ∃ s2 : DepthProof Γ d, s1.Extends s2 rowCost ∧ Row s2.lines t₀) :
    ∃ st' : DepthProof Γ d, st.Extends st' ((n + 1) * rowCost) ∧
      ∀ t ≤ n, Row st'.lines t := by
  have haux : ∀ (len : ℕ), len ≤ n →
      ∃ s1 : DepthProof Γ d,
        st.Extends s1 ((len + 1) * rowCost) ∧
        ∀ t, n - len ≤ t → t ≤ n → Row s1.lines t := by
    intro len
    induction len with
    | zero =>
      intro _
      obtain ⟨s0, e0, h0⟩ := hbase
      refine ⟨s0, e0.mono (by simp), fun t ht1 ht2 => ?_⟩
      have htn : t = n := by omega
      exact htn ▸ h0
    | succ len ih =>
      intro hlen
      obtain ⟨s1, e1, h1⟩ := ih (Nat.le_of_succ_le hlen)
      let t₀ : ℕ := n - (len + 1)
      have ht₀ : t₀ < n := by omega
      obtain ⟨s2, e2, h2⟩ := hstep t₀ ht₀ s1 e1.subset (h1 (t₀ + 1) (by omega) (by omega))
      refine ⟨s2, (e1.trans e2).mono ?_, fun t ht1 ht2 => ?_⟩
      · simp only [Nat.succ_mul]
        omega
      · rcases Nat.eq_or_lt_of_le ht1 with rfl | hlt
        · exact h2
        · exact hmono e2.subset (h1 t (by omega) ht2)
  obtain ⟨st', e, hall⟩ := haux n le_rfl
  exact ⟨st', e, fun t ht => hall t (by omega) ht⟩

/-- Every disjunct of a disjunction already in `st` satisfies `x.depth + 1 ≤ d`. -/
private theorem DepthProof.mem_or_depth_le {Γ : List (TCFormula V)} {d : ℕ}
    {st : DepthProof Γ d} {fs : List (TCFormula V)} {x : TCFormula V}
    (hmem : .or fs ∈ st.lines) (hx : x ∈ fs) : x.depth + 1 ≤ d :=
  (TCFormula.depth_lt_of_mem_or hx).trans_le (st.depth_le (.or fs) hmem)

/-- Derive `(TCFormula.or fs).depth ≤ d` from `x.depth + 1 ≤ d` on every disjunct `x ∈ fs`. -/
private theorem depth_or_le_of_add_one_le {fs : List (TCFormula V)} {d : ℕ}
    (h : ∀ x ∈ fs, x.depth + 1 ≤ d) : (TCFormula.or fs).depth ≤ d := by
  cases d with
  | zero =>
    cases fs with
    | nil => simp
    | cons x _ =>
      have := h x List.mem_cons_self
      omega
  | succ d' =>
    exact TCFormula.depth_or_le fun x hx => by
      have := h x hx
      omega

/-- Helper: weaken a disjunction already in `st` to a target disjunction `gs`, adding one line. -/
theorem step_weaken {Γ : List (TCFormula V)} {d : ℕ} (st : DepthProof Γ d)
    {fs gs : List (TCFormula V)} (hmem : .or fs ∈ st.lines) (hsub : ∀ x ∈ fs, x ∈ gs)
    (hd : (TCFormula.or gs).depth ≤ d) :
    ∃ st' : DepthProof Γ d, st.Extends st' (TCFormula.or gs).subSize ∧ .or gs ∈ st'.lines :=
  st.step_push (.or gs) (st.proof.weaken hmem hsub) hd

/-- Helper: reorder or contract a disjunction already in `st`, extracting the depth bound
automatically from `st`. -/
private theorem step_weaken_sub {Γ : List (TCFormula V)} {d : ℕ} (st : DepthProof Γ d)
    {fs gs : List (TCFormula V)} (hmem : .or fs ∈ st.lines)
    (hsub : ∀ x ∈ fs, x ∈ gs) (hrev : ∀ x ∈ gs, x ∈ fs) :
    ∃ st' : DepthProof Γ d, st.Extends st' (TCFormula.or gs).subSize ∧ .or gs ∈ st'.lines :=
  step_weaken st hmem hsub
    (depth_or_le_of_add_one_le fun _ hx => st.mem_or_depth_le hmem (hrev _ hx))

/-- Helper: cut two disjunctions already in `st`, adding one line. -/
private theorem step_cut {Γ : List (TCFormula V)} {d : ℕ} (st : DepthProof Γ d)
    {a : TCFormula V} {fs gs : List (TCFormula V)}
    (h1 : .or (a :: fs) ∈ st.lines) (h2 : .or (a.neg :: gs) ∈ st.lines)
    (hd : (TCFormula.or (fs ++ gs)).depth ≤ d) :
    ∃ st' : DepthProof Γ d, st.Extends st' (TCFormula.or (fs ++ gs)).subSize ∧
      .or (fs ++ gs) ∈ st'.lines :=
  st.step_push (.or (fs ++ gs)) (st.proof.cut h1 h2) hd

/-- Size of the empty disjunction `TCFormula.or []`. -/
theorem subSize_or_nil : (TCFormula.or ([] : List (TCFormula V))).subSize = 1 := by simp

/-- Size recurrence for `TCFormula.or (a :: as)`. -/
theorem subSize_or_cons (a : TCFormula V) (as : List (TCFormula V)) :
    (TCFormula.or (a :: as)).subSize = a.subSize + (TCFormula.or as).subSize := by
  simp only [TCFormula.subSize_or, List.map_cons, List.sum_cons]
  omega

/-- Equality between `(TCFormula.atLeast m fs).subSize` and `(TCFormula.or fs).subSize`. -/
theorem subSize_atLeast_eq_or (m : ℕ) (fs : List (TCFormula V)) :
    (TCFormula.atLeast m fs).subSize = (TCFormula.or fs).subSize := by
  simp only [TCFormula.subSize_atLeast, TCFormula.subSize_or]

/-- Size recurrence for `TCFormula.atLeast m (a :: as)`. -/
theorem subSize_atLeast_cons (m : ℕ) (a : TCFormula V) (as : List (TCFormula V)) :
    (TCFormula.atLeast m (a :: as)).subSize = a.subSize + (TCFormula.or as).subSize := by
  rw [subSize_atLeast_eq_or, subSize_or_cons]

private theorem four_le_step_budget (a b : TCFormula V) (as bs ctx : List (TCFormula V)) :
    4 ≤ a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or ctx).subSize := by
  have := a.subSize_pos
  have := b.subSize_pos
  have := (TCFormula.or as).subSize_pos
  have := (TCFormula.or bs).subSize_pos
  omega

/-- Depth bound `≤ 2` for `TCFormula.atLeast m (a :: as)` from depth `≤ 1` inputs. -/
private theorem depth_atLeast_cons_le {m : ℕ} {a : TCFormula V} {as : List (TCFormula V)}
    (ha : a.depth ≤ 1) (has : ∀ x ∈ as, x.depth ≤ 1) :
    (TCFormula.atLeast m (a :: as)).depth ≤ 2 :=
  TCFormula.depth_atLeast_le fun x hx => (List.mem_cons.mp hx).elim (· ▸ ha) (has x)

/-- A binary disjunction of depth-`≤ 2` formulas has depth `≤ 3`. -/
theorem depth_or_pair_le_three (x y : TCFormula V)
    (hx : x.depth ≤ 2) (hy : y.depth ≤ 2) : (TCFormula.or [x, y]).depth ≤ 3 :=
  TCFormula.depth_or_le fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> assumption

/-- A triple disjunction of depth-`≤ 2` formulas has depth `≤ 3`. -/
private theorem depth_or_triple_le_three (x y z : TCFormula V)
    (hx : x.depth ≤ 2) (hy : y.depth ≤ 2) (hz : z.depth ≤ 2) :
    (TCFormula.or [x, y, z]).depth ≤ 3 :=
  TCFormula.depth_or_le fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> assumption

private theorem depth_neg_atLeast_le {k : ℕ} {fs : List (TCFormula V)}
    (h : ∀ x ∈ fs, x.depth ≤ 1) : (TCFormula.atLeast k fs).neg.depth ≤ 2 := by
  rw [TCFormula.depth_neg]
  exact TCFormula.depth_atLeast_le h

private theorem depth_neg_atLeast_cons_le {k : ℕ} {a : TCFormula V} {fs : List (TCFormula V)}
    (ha : a.depth ≤ 1) (hfs : ∀ x ∈ fs, x.depth ≤ 1) :
    (TCFormula.atLeast k (a :: fs)).neg.depth ≤ 2 := by
  rw [TCFormula.depth_neg]
  exact depth_atLeast_cons_le ha hfs

/-- Emit the threshold base axiom `Th₀(fs)` in depth `≤ 3`. -/
theorem step_atLeastZero {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    {fs : List (TCFormula V)} (hfs : ∀ x ∈ fs, x.depth ≤ 1) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (TCFormula.or [.atLeast 0 fs]).subSize ∧
      .or [.atLeast 0 fs] ∈ st'.lines := by
  have hd : (TCFormula.or [.atLeast 0 fs]).depth ≤ 3 :=
    TCFormula.depth_or_le fun x hx => (List.mem_singleton.mp hx) ▸ TCFormula.depth_atLeast_le hfs
  exact st.step_push _ (st.proof.atLeastZero fs) hd

/-- Emit the threshold base axiom `¬Th_{k+1}([])` in depth `≤ 3` and size `2`. -/
theorem step_atLeastNil {Γ : List (TCFormula V)} (st : DepthProof Γ 3) (k : ℕ) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' 2 ∧ .or [(TCFormula.atLeast (k + 1) []).neg] ∈ st'.lines := by
  have hd : (TCFormula.or [(TCFormula.atLeast (k + 1) []).neg] : TCFormula V).depth ≤ 3 :=
    TCFormula.depth_or_le fun x hx => by
      rw [List.mem_singleton.mp hx, TCFormula.depth_neg, TCFormula.depth_atLeast_nil]
      exact Nat.zero_le 2
  have hsz : (TCFormula.or [(TCFormula.atLeast (k + 1) []).neg] : TCFormula V).subSize = 2 := by
    simp
  obtain ⟨st', e, hm⟩ := st.step_push _ (st.proof.atLeastNil k) hd
  exact ⟨st', e.mono (le_of_eq hsz), hm⟩

/-- Emit the threshold recursive intro (right) axiom in depth `≤ 3`. -/
private theorem step_atLeastConsIntroRight {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    (k : ℕ) {a : TCFormula V} {fs : List (TCFormula V)}
    (ha : a.depth ≤ 1) (hfs : ∀ x ∈ fs, x.depth ≤ 1) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st'
        (TCFormula.or [(TCFormula.atLeast (k + 1) fs).neg, .atLeast (k + 1) (a :: fs)]).subSize ∧
      .or [(TCFormula.atLeast (k + 1) fs).neg, .atLeast (k + 1) (a :: fs)] ∈ st'.lines :=
  st.step_push _ (st.proof.atLeastConsIntroRight k a fs)
    (depth_or_pair_le_three _ _ (depth_neg_atLeast_le hfs) (depth_atLeast_cons_le ha hfs))

/-- Emit the threshold recursive intro (left) axiom in depth `≤ 3`. -/
private theorem step_atLeastConsIntroLeft {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    (k : ℕ) {a : TCFormula V} {fs : List (TCFormula V)}
    (ha : a.depth ≤ 1) (hfs : ∀ x ∈ fs, x.depth ≤ 1) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st'
        (TCFormula.or [a.neg, (TCFormula.atLeast k fs).neg, .atLeast (k + 1) (a :: fs)]).subSize ∧
      .or [a.neg, (TCFormula.atLeast k fs).neg, .atLeast (k + 1) (a :: fs)] ∈ st'.lines :=
  st.step_push _ (st.proof.atLeastConsIntroLeft k a fs)
    (depth_or_triple_le_three _ _ _
      (by
        rw [TCFormula.depth_neg]
        omega)
      (depth_neg_atLeast_le hfs) (depth_atLeast_cons_le ha hfs))

/-- Emit the threshold recursive elim (head) axiom in depth `≤ 3`. -/
private theorem step_atLeastConsElimHead {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    (k : ℕ) {a : TCFormula V} {fs : List (TCFormula V)}
    (ha : a.depth ≤ 1) (hfs : ∀ x ∈ fs, x.depth ≤ 1) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st'
        (TCFormula.or [(TCFormula.atLeast (k + 1) (a :: fs)).neg,
          .atLeast (k + 1) fs, a]).subSize ∧
      .or [(TCFormula.atLeast (k + 1) (a :: fs)).neg, .atLeast (k + 1) fs, a] ∈ st'.lines :=
  st.step_push _ (st.proof.atLeastConsElimHead k a fs)
    (depth_or_triple_le_three _ _ _ (depth_neg_atLeast_cons_le ha hfs)
      (TCFormula.depth_atLeast_le hfs) (by omega))

/-- Emit the threshold recursive elim (tail) axiom in depth `≤ 3`. -/
private theorem step_atLeastConsElimTail {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    (k : ℕ) {a : TCFormula V} {fs : List (TCFormula V)}
    (ha : a.depth ≤ 1) (hfs : ∀ x ∈ fs, x.depth ≤ 1) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st'
        (TCFormula.or [(TCFormula.atLeast (k + 1) (a :: fs)).neg,
          .atLeast (k + 1) fs, .atLeast k fs]).subSize ∧
      .or [(TCFormula.atLeast (k + 1) (a :: fs)).neg,
        .atLeast (k + 1) fs, .atLeast k fs] ∈ st'.lines :=
  st.step_push _ (st.proof.atLeastConsElimTail k a fs)
    (depth_or_triple_le_three _ _ _ (depth_neg_atLeast_cons_le ha hfs)
      (TCFormula.depth_atLeast_le hfs) (TCFormula.depth_atLeast_le hfs))

/-- Cut `a` out of `.or fs₁` (containing `a`) and `.or fs₂` (containing `a.neg`), producing
`.or target` in 4 lines whenever every disjunct of `target` comes from `fs₁` or `fs₂`. All depth
bounds are derived automatically from `st`. -/
theorem step_cut_sub {Γ : List (TCFormula V)} {d : ℕ} (st : DepthProof Γ d)
    {a : TCFormula V} {fs₁ fs₂ target : List (TCFormula V)}
    (h1 : .or fs₁ ∈ st.lines) (h2 : .or fs₂ ∈ st.lines)
    (ha : a ∈ fs₁)
    (hsub1 : ∀ x ∈ fs₁, x = a ∨ x ∈ target)
    (hsub2 : ∀ x ∈ fs₂, x = a.neg ∨ x ∈ target)
    (ht : ∀ x ∈ target, x ∈ fs₁ ∨ x ∈ fs₂) :
    ∃ st' : DepthProof Γ d,
      st.Extends st' (2 * a.subSize + 5 * (TCFormula.or target).subSize) ∧
      .or target ∈ st'.lines := by
  have ha_dep : a.depth + 1 ≤ d := st.mem_or_depth_le h1 ha
  have ht_dep : ∀ x ∈ target, x.depth + 1 ≤ d := fun x hx =>
    (ht x hx).elim (st.mem_or_depth_le h1) (st.mem_or_depth_le h2)
  have hd_t : (TCFormula.or target).depth ≤ d := depth_or_le_of_add_one_le ht_dep
  have hd_a : (TCFormula.or (a :: target)).depth ≤ d :=
    depth_or_le_of_add_one_le fun x hx => (List.mem_cons.mp hx).elim (· ▸ ha_dep) (ht_dep x)
  have hd_na : (TCFormula.or (a.neg :: target)).depth ≤ d :=
    depth_or_le_of_add_one_le fun x hx =>
      (List.mem_cons.mp hx).elim
        (fun h => h ▸ by
          rw [TCFormula.depth_neg]
          exact ha_dep)
        (ht_dep x)
  have hd_tt : (TCFormula.or (target ++ target)).depth ≤ d :=
    depth_or_le_of_add_one_le fun x hx => (List.mem_append.mp hx).elim (ht_dep x) (ht_dep x)
  obtain ⟨st₁, e₁, hm₁⟩ := step_weaken st h1 (fun x hx =>
    (hsub1 x hx).elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _)) hd_a
  obtain ⟨st₂, e₂, hm₂⟩ := step_weaken st₁ (e₁.mem h2) (fun x hx =>
    (hsub2 x hx).elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _)) hd_na
  obtain ⟨st₃, e₃, hm₃⟩ := step_cut st₂ (e₂.mem hm₁) hm₂ hd_tt
  obtain ⟨st₄, e₄, hm₄⟩ := step_weaken st₃ hm₃ (fun x hx => (List.mem_append.mp hx).elim id id) hd_t
  refine ⟨st₄, ((e₁.trans e₂).trans e₃ |>.trans e₄).mono ?_, hm₄⟩
  have hsz_a := subSize_or_cons a target
  have hsz_na : (TCFormula.or (a.neg :: target)).subSize =
      a.subSize + (TCFormula.or target).subSize := by rw [subSize_or_cons, TCFormula.subSize_neg]
  have hsz_tt : (TCFormula.or (target ++ target)).subSize ≤ 2 * (TCFormula.or target).subSize := by
    simp only [TCFormula.subSize_or, List.map_append, List.sum_append]
    omega
  omega

/-- Unmerge `gs ++ [x.neg]` into `[.or gs, x.neg]` and reorder to `[x.neg, .or gs]`
in depth `≤ 3`. -/
theorem step_unmerge_occ_succ {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    {gs : List (TCFormula V)} {x : TCFormula V}
    (hmem : .or (gs ++ [x.neg]) ∈ st.lines)
    (hx_dep : x.depth ≤ 2) (hgs_dep : (TCFormula.or gs).depth ≤ 2) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (2 * ((TCFormula.or gs).subSize + x.subSize + 1)) ∧
      .or [x.neg, .or gs] ∈ st'.lines := by
  have hd_na : x.neg.depth ≤ 2 := by
    rw [TCFormula.depth_neg]
    exact hx_dep
  have hp : IsProof Γ (.or [.or gs, x.neg] :: st.lines) :=
    st.proof.orUnmerge (fs₁ := []) (fs₂ := gs) (fs₃ := [x.neg]) hmem
  obtain ⟨s1, e1, hm1⟩ := st.step_push (.or [.or gs, x.neg]) hp
    (depth_or_pair_le_three (.or gs) x.neg hgs_dep hd_na)
  obtain ⟨s2, e2, hm2⟩ := step_weaken_sub s1 (gs := [x.neg, .or gs]) hm1 (by grind) (by grind)
  refine ⟨s2, (e1.trans e2).mono ?_, hm2⟩
  simp only [subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg]
  omega

/-- Head-contributes branch of `step_atLeast_cons_mono`: derives
`¬Th_{k+1}(a :: as) ∨ ¬Th_l(bs) ∨ Th_{l+1}(b :: bs) ∨ ctx` in depth `≤ 3`. -/
private theorem step_atLeast_cons_head_branch {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    {k l : ℕ} {a b : TCFormula V} {as bs ctx : List (TCFormula V)}
    (hab : .or [a.neg, b] ∈ st.lines)
    (h_hi : .or ((TCFormula.atLeast (k + 1) as).neg :: .atLeast (l + 1) bs :: ctx) ∈ st.lines)
    (ha_dep : a.depth ≤ 1) (hb_dep : b.depth ≤ 1)
    (has_dep : ∀ x ∈ as, x.depth ≤ 1) (hbs_dep : ∀ x ∈ bs, x.depth ≤ 1) :
    let B := a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or ctx).subSize
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (55 * B) ∧
      .or ((TCFormula.atLeast (k + 1) (a :: as)).neg :: (TCFormula.atLeast l bs).neg ::
        .atLeast (l + 1) (b :: bs) :: ctx) ∈ st'.lines := by
  intro B
  obtain ⟨st1, e1, hEH⟩ := step_atLeastConsElimHead st k ha_dep has_dep
  obtain ⟨st2, e2, hIR⟩ := step_atLeastConsIntroRight st1 l hb_dep hbs_dep
  obtain ⟨st3, e3, hIL⟩ := step_atLeastConsIntroLeft st2 l hb_dep hbs_dep
  have e03 := (e1.trans e2).trans e3
  let T1 := [(TCFormula.atLeast (k + 1) (a :: as)).neg, .atLeast (k + 1) as, b]
  obtain ⟨st4, e4, hm1⟩ := step_cut_sub st3 (a := a) (target := T1)
    (e3.mem (e2.mem hEH)) (e03.mem hab) (by simp) (by grind) (by grind) (by grind)
  let T2 := (TCFormula.atLeast (k + 1) (a :: as)).neg :: b :: .atLeast (l + 1) bs :: ctx
  obtain ⟨st5, e5, hm2⟩ := step_cut_sub st4 (a := .atLeast (k + 1) as) (target := T2)
    hm1 (e4.mem (e03.mem h_hi)) (by simp [T1]) (by grind) (by grind) (by grind)
  let T3 := (TCFormula.atLeast (k + 1) (a :: as)).neg :: b :: .atLeast (l + 1) (b :: bs) :: ctx
  obtain ⟨st6, e6, hm3⟩ := step_cut_sub st5 (a := .atLeast (l + 1) bs) (target := T3)
    hm2 (e5.mem (e4.mem (e3.mem hIR))) (by simp [T2]) (by grind) (by grind) (by grind)
  let T4 := (TCFormula.atLeast (k + 1) (a :: as)).neg :: (TCFormula.atLeast l bs).neg ::
    .atLeast (l + 1) (b :: bs) :: ctx
  obtain ⟨st7, e7, hm4⟩ := step_cut_sub st6 (a := b) (target := T4)
    hm3 (e6.mem (e5.mem (e4.mem hIL))) (by simp [T3]) (by grind) (by grind) (by grind)
  refine ⟨st7, ((((e03.trans e4).trans e5).trans e6).trans e7).mono ?_, hm4⟩
  have hBpos : 4 ≤ B := four_le_step_budget a b as bs ctx
  simp only [T1, T2, T3, T4, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
    subSize_atLeast_eq_or, B] at hBpos ⊢
  omega

/-- Tail-contributes branch of `step_atLeast_cons_mono`: derives
`¬Th_{k+1}(a :: as) ∨ Th_l(bs) ∨ Th_{l+1}(b :: bs) ∨ ctx` in depth `≤ 3`. -/
private theorem step_atLeast_cons_tail_branch {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    {k l : ℕ} {a b : TCFormula V} {as bs ctx : List (TCFormula V)}
    (h_hi : .or ((TCFormula.atLeast (k + 1) as).neg :: .atLeast (l + 1) bs :: ctx) ∈ st.lines)
    (h_lo : .or ((TCFormula.atLeast k as).neg :: .atLeast l bs :: ctx) ∈ st.lines)
    (ha_dep : a.depth ≤ 1) (hb_dep : b.depth ≤ 1)
    (has_dep : ∀ x ∈ as, x.depth ≤ 1) (hbs_dep : ∀ x ∈ bs, x.depth ≤ 1) :
    let B := a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or ctx).subSize
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (45 * B) ∧
      .or ((TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast l bs ::
        .atLeast (l + 1) (b :: bs) :: ctx) ∈ st'.lines := by
  intro B
  obtain ⟨st1, e1, hET⟩ := step_atLeastConsElimTail st k ha_dep has_dep
  obtain ⟨st2, e2, hIR⟩ := step_atLeastConsIntroRight st1 l hb_dep hbs_dep
  have e02 := e1.trans e2
  let T1 := (TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast k as :: .atLeast (l + 1) bs :: ctx
  obtain ⟨st3, e3, hm1⟩ := step_cut_sub st2 (a := .atLeast (k + 1) as) (target := T1)
    (e2.mem hET) (e02.mem h_hi) (by simp) (by grind) (by grind) (by grind)
  let T2 :=
    (TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast k as :: .atLeast (l + 1) (b :: bs) :: ctx
  obtain ⟨st4, e4, hm2⟩ := step_cut_sub st3 (a := .atLeast (l + 1) bs) (target := T2)
    hm1 (e3.mem hIR) (by simp [T1]) (by grind) (by grind) (by grind)
  let T3 :=
    (TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast l bs :: .atLeast (l + 1) (b :: bs) :: ctx
  obtain ⟨st5, e5, hm3⟩ := step_cut_sub st4 (a := .atLeast k as) (target := T3)
    hm2 (e4.mem (e3.mem (e02.mem h_lo))) (by simp [T2]) (by grind) (by grind) (by grind)
  refine ⟨st5, (((e02.trans e3).trans e4).trans e5).mono ?_, hm3⟩
  have hBpos : 4 ≤ B := four_le_step_budget a b as bs ctx
  simp only [T1, T2, T3, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
    subSize_atLeast_eq_or, B] at hBpos ⊢
  omega

/-- Generic constant-step monotonicity lemma for `atLeast` under cons:
from `a → b`, `Th_{k+1}(as) → Th_{l+1}(bs) ∨ ctx`, and `Th_k(as) → Th_l(bs) ∨ ctx`,
derive `Th_{k+1}(a :: as) → Th_{l+1}(b :: bs) ∨ ctx` in depth `≤ 3`. -/
theorem step_atLeast_cons_mono {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    {k l : ℕ} {a b : TCFormula V} {as bs ctx : List (TCFormula V)}
    (hab : .or [a.neg, b] ∈ st.lines)
    (h_hi : .or ((TCFormula.atLeast (k + 1) as).neg :: .atLeast (l + 1) bs :: ctx) ∈ st.lines)
    (h_lo : .or ((TCFormula.atLeast k as).neg :: .atLeast l bs :: ctx) ∈ st.lines)
    (ha_dep : a.depth ≤ 1) (hb_dep : b.depth ≤ 1)
    (has_dep : ∀ x ∈ as, x.depth ≤ 1) (hbs_dep : ∀ x ∈ bs, x.depth ≤ 1) :
    let B := a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or ctx).subSize
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (120 * B) ∧
      .or ((TCFormula.atLeast (k + 1) (a :: as)).neg ::
        .atLeast (l + 1) (b :: bs) :: ctx) ∈ st'.lines := by
  intro B
  obtain ⟨st1, e1, hHead⟩ := step_atLeast_cons_head_branch st hab h_hi
    ha_dep hb_dep has_dep hbs_dep
  obtain ⟨st2, e2, hTail⟩ := step_atLeast_cons_tail_branch st1 (e1.mem h_hi) (e1.mem h_lo)
    ha_dep hb_dep has_dep hbs_dep
  let T := (TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast (l + 1) (b :: bs) :: ctx
  obtain ⟨st3, e3, hm⟩ := step_cut_sub st2 (a := .atLeast l bs) (target := T)
    hTail (e2.mem hHead) (by simp) (by grind) (by grind) (by grind)
  refine ⟨st3, ((e1.trans e2).trans e3).mono ?_, hm⟩
  have hBpos : 4 ≤ B := four_le_step_budget a b as bs ctx
  simp only [T, subSize_or_cons, TCFormula.subSize_neg, subSize_atLeast_eq_or, B] at hBpos ⊢
  omega

/-- Shared step for shifted thresholds: from `pLit → b` and `Th_m(as) → Th_m(bs)`,
derive `¬pLit ∨ ¬Th_m(as) ∨ Th_{m+1}(b :: bs)` in depth `≤ 3`. -/
private theorem step_pLit_atLeast_cons {Γ : List (TCFormula V)} (st : DepthProof Γ 3) (m : ℕ)
    {b pLit : TCFormula V} {as bs : List (TCFormula V)}
    (h_p_b : .or [pLit.neg, b] ∈ st.lines)
    (h_mono : .or [(TCFormula.atLeast m as).neg, .atLeast m bs] ∈ st.lines)
    (hp_sz : pLit.subSize = 1) (hb_dep : b.depth ≤ 1) (hbs_dep : ∀ x ∈ bs, x.depth ≤ 1) :
    let B := b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize + 1
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (28 * B) ∧
      .or [pLit.neg, (TCFormula.atLeast m as).neg, .atLeast (m + 1) (b :: bs)] ∈ st'.lines := by
  intro B
  obtain ⟨sC1, eC1, hIL⟩ := step_atLeastConsIntroLeft st m hb_dep hbs_dep
  let U1 := [pLit.neg, (TCFormula.atLeast m bs).neg, .atLeast (m + 1) (b :: bs)]
  obtain ⟨sC2, eC2, hmU1⟩ := step_cut_sub sC1 (a := b) (target := U1) (eC1.mem h_p_b) hIL (by simp)
    (by grind) (by grind) (by grind)
  let U2 := [pLit.neg, (TCFormula.atLeast m as).neg, .atLeast (m + 1) (b :: bs)]
  obtain ⟨sC3, eC3, hmU2⟩ := step_cut_sub sC2 (a := .atLeast m bs) (target := U2)
    (eC2.mem (eC1.mem h_mono)) hmU1 (by simp) (by grind) (by grind) (by grind)
  refine ⟨sC3, ((eC1.trans eC2).trans eC3).mono ?_, hmU2⟩
  have hb_pos := b.subSize_pos
  have has_pos := (TCFormula.or as).subSize_pos
  have hbs_pos := (TCFormula.or bs).subSize_pos
  simp only [U1, U2, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
    subSize_atLeast_eq_or, hp_sz, B]
  omega

/-- Helper for the `K = 0` shifted-threshold step in `PHP^{n+1}_n` refutations. -/
theorem step_shift_zero {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    {a b pLit : TCFormula V} {as bs ps : List (TCFormula V)}
    (h_p_b : .or [pLit.neg, b] ∈ st.lines)
    (h_mono : .or [(TCFormula.atLeast 0 as).neg, .atLeast 0 bs] ∈ st.lines)
    (hH0 : .or ((TCFormula.atLeast 0 as).neg :: .atLeast 1 bs :: (ps ++ [pLit])) ∈ st.lines)
    (hp_sz : pLit.subSize = 1) (ha_dep : a.depth ≤ 1) (hb_dep : b.depth ≤ 1)
    (has_dep : ∀ x ∈ as, x.depth ≤ 1) (hbs_dep : ∀ x ∈ bs, x.depth ≤ 1) :
    let B := a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or (pLit :: ps)).subSize
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (240 * B) ∧
      .or ((TCFormula.atLeast 0 (a :: as)).neg :: .atLeast 1 (b :: bs) :: ps) ∈ st'.lines := by
  intro B
  obtain ⟨sC, eC, hmU2⟩ := step_pLit_atLeast_cons st 0 h_p_b h_mono hp_sz hb_dep hbs_dep
  obtain ⟨sT1, eT1, hZ⟩ := step_atLeastZero sC has_dep
  let UT := [pLit.neg, .atLeast 1 (b :: bs)]
  obtain ⟨sT2, eT2, hmUT⟩ := step_cut_sub sT1 (a := .atLeast 0 as) (target := UT)
    hZ (eT1.mem hmU2) (by simp) (by grind) (by grind) (by grind)
  let UF1 := .atLeast 1 bs :: pLit :: ps
  obtain ⟨sF1, eF1, hmUF1⟩ := step_cut_sub sT2 (a := .atLeast 0 as) (target := UF1)
    (eT2.mem hZ) (eT2.mem (eT1.mem (eC.mem hH0))) (by simp) (by grind) (by grind) (by grind)
  obtain ⟨sF2, eF2, hIR0⟩ := step_atLeastConsIntroRight sF1 0 hb_dep hbs_dep
  let UF := .atLeast 1 (b :: bs) :: pLit :: ps
  obtain ⟨sF3, eF3, hmUF⟩ := step_cut_sub sF2 (a := .atLeast 1 bs) (target := UF)
    (eF2.mem hmUF1) hIR0 (by simp [UF1]) (by grind) (by grind) (by grind)
  let UPre := .atLeast 1 (b :: bs) :: ps
  obtain ⟨sPre, ePre, hmPre⟩ := step_cut_sub sF3 (a := pLit) (target := UPre)
    hmUF (eF3.mem (eF2.mem (eF1.mem hmUT))) (by simp [UF]) (by grind) (by grind) (by grind)
  have hdFin : (TCFormula.or ((TCFormula.atLeast 0 (a :: as)).neg :: UPre)).depth ≤ 3 :=
    depth_or_le_of_add_one_le fun x hx => (List.mem_cons.mp hx).elim
      (fun h => h ▸ by
        rw [TCFormula.depth_neg]
        exact Nat.succ_le_succ (depth_atLeast_cons_le ha_dep has_dep))
      (sPre.mem_or_depth_le hmPre)
  obtain ⟨sFin, eFin, hmFin⟩ := step_weaken sPre hmPre (fun _ => List.mem_cons_of_mem _) hdFin
  have eAll := (((((eC.trans eT1).trans eT2).trans eF1).trans eF2).trans eF3).trans ePre
  refine ⟨sFin, (eAll.trans eFin).mono ?_, hmFin⟩
  have hps_le : (TCFormula.or ps).subSize + 1 = (TCFormula.or (pLit :: ps)).subSize := by
    rw [subSize_or_cons, hp_sz]
    omega
  have hBpos : 4 ≤ B := four_le_step_budget a b as bs (pLit :: ps)
  simp only [UT, UF1, UF, UPre, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
    subSize_atLeast_eq_or, hp_sz, B] at hps_le hBpos ⊢
  omega

/-- Helper for the `K = k' + 1` shifted-threshold step in `PHP^{n+1}_n` refutations. -/
theorem step_shift_succ {Γ : List (TCFormula V)} (st : DepthProof Γ 3) (k' : ℕ)
    {a b pLit : TCFormula V} {as bs ps : List (TCFormula V)}
    (h_not_a : .or [a.neg, pLit.neg] ∈ st.lines)
    (h_a_b : .or [a.neg, b] ∈ st.lines)
    (h_p_b : .or [pLit.neg, b] ∈ st.lines)
    (h_mono : .or [(TCFormula.atLeast (k' + 1) as).neg, .atLeast (k' + 1) bs] ∈ st.lines)
    (hH_hi : .or ((TCFormula.atLeast (k' + 1) as).neg :: .atLeast (k' + 2) bs :: (ps ++ [pLit])) ∈
      st.lines)
    (hH_lo : .or ((TCFormula.atLeast k' as).neg :: .atLeast (k' + 1) bs :: (ps ++ [pLit])) ∈
      st.lines)
    (hp_sz : pLit.subSize = 1) (ha_dep : a.depth ≤ 1) (hb_dep : b.depth ≤ 1)
    (has_dep : ∀ x ∈ as, x.depth ≤ 1) (hbs_dep : ∀ x ∈ bs, x.depth ≤ 1) :
    let B := a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or (pLit :: ps)).subSize
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (240 * B) ∧
      .or ((TCFormula.atLeast (k' + 1) (a :: as)).neg ::
        .atLeast (k' + 2) (b :: bs) :: ps) ∈ st'.lines := by
  intro B
  obtain ⟨sC, eC, hmU2⟩ := step_pLit_atLeast_cons st (k' + 1) h_p_b h_mono hp_sz hb_dep hbs_dep
  obtain ⟨sT1, eT1, hEH⟩ := step_atLeastConsElimHead sC k' ha_dep has_dep
  let UT1 := [pLit.neg, (TCFormula.atLeast (k' + 1) (a :: as)).neg, .atLeast (k' + 1) as]
  obtain ⟨sT2, eT2, hmUT1⟩ := step_cut_sub sT1 (a := a) (target := UT1)
    hEH (eT1.mem (eC.mem h_not_a)) (by simp) (by grind) (by grind) (by grind)
  let UT := [pLit.neg, (TCFormula.atLeast (k' + 1) (a :: as)).neg, .atLeast (k' + 2) (b :: bs)]
  obtain ⟨sT3, eT3, hmUT⟩ := step_cut_sub sT2 (a := .atLeast (k' + 1) as) (target := UT)
    hmUT1 (eT2.mem (eT1.mem hmU2)) (by simp [UT1]) (by grind) (by grind) (by grind)
  have e0T := ((eC.trans eT1).trans eT2).trans eT3
  obtain ⟨sF1, eF1, hm_hi⟩ := step_weaken_sub sT3 (e0T.mem hH_hi)
    (gs := (TCFormula.atLeast (k' + 1) as).neg :: .atLeast (k' + 2) bs :: pLit :: ps)
    (by grind) (by grind)
  obtain ⟨sF2, eF2, hm_lo⟩ := step_weaken_sub sF1 (eF1.mem (e0T.mem hH_lo))
    (gs := (TCFormula.atLeast k' as).neg :: .atLeast (k' + 1) bs :: pLit :: ps)
    (by grind) (by grind)
  obtain ⟨sF3, eF3, hmUF⟩ := step_atLeast_cons_mono sF2 (ctx := pLit :: ps)
    (eF2.mem (eF1.mem (e0T.mem h_a_b))) (eF2.mem hm_hi) hm_lo ha_dep hb_dep has_dep hbs_dep
  let UFin := (TCFormula.atLeast (k' + 1) (a :: as)).neg :: .atLeast (k' + 2) (b :: bs) :: ps
  obtain ⟨sFin, eFin, hmFin⟩ := step_cut_sub sF3 (a := pLit) (target := UFin)
    hmUF (eF3.mem (eF2.mem (eF1.mem hmUT))) (by simp) (by grind) (by grind) (by grind)
  refine ⟨sFin, ((((e0T.trans eF1).trans eF2).trans eF3).trans eFin).mono ?_, hmFin⟩
  have hps_le : (TCFormula.or ps).subSize + 1 = (TCFormula.or (pLit :: ps)).subSize := by
    rw [subSize_or_cons, hp_sz]
    omega
  have hBpos : 4 ≤ B := four_le_step_budget a b as bs (pLit :: ps)
  simp only [UT1, UT, UFin, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
    subSize_atLeast_eq_or, hp_sz, B] at hps_le hBpos ⊢
  omega

/-- Constant-budget cons step for the final top-threshold contradiction `¬Th_{k'+1}(a :: as)`. -/
theorem step_top_contradiction_cons {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    (k' : ℕ) {a : TCFormula V} {as : List (TCFormula V)}
    (h_hi : .or [(TCFormula.atLeast (k' + 1) as).neg] ∈ st.lines)
    (h_lo : .or [(TCFormula.atLeast k' as).neg] ∈ st.lines)
    (ha_dep : a.depth ≤ 1) (has_dep : ∀ x ∈ as, x.depth ≤ 1)
    {B : ℕ} (hB6 : 6 ≤ B)
    (hsz_aas : (TCFormula.or (a :: as)).subSize ≤ B) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (24 * B) ∧
      .or [(TCFormula.atLeast (k' + 1) (a :: as)).neg] ∈ st'.lines := by
  obtain ⟨sC, eC, hET⟩ := step_atLeastConsElimTail st k' ha_dep has_dep
  let U1 := [(TCFormula.atLeast (k' + 1) (a :: as)).neg, .atLeast k' as]
  obtain ⟨sD, eD, hmU1⟩ := step_cut_sub sC (a := .atLeast (k' + 1) as) (target := U1)
    hET (eC.mem h_hi) (by simp) (by grind) (by grind) (by grind)
  let U2 := [(TCFormula.atLeast (k' + 1) (a :: as)).neg]
  obtain ⟨sE, eE, hmU2⟩ := step_cut_sub sD (a := .atLeast k' as) (target := U2)
    hmU1 (eD.mem (eC.mem h_lo)) (by simp [U1]) (by grind) (by grind) (by grind)
  refine ⟨sE, ((eC.trans eD).trans eE).mono ?_, hmU2⟩
  simp only [U1, U2, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
    subSize_atLeast_eq_or] at hsz_aas ⊢
  omega

end DepthProofEngine

end TC0Frege

end Cslib.Logic.PL
