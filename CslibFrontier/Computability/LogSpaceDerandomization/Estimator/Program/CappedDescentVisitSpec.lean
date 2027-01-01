/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentCandEqVisit
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentBelow
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentStop

/-!
# The specifications of the visits of the capped descent

The visits of the vertex test run the descent tour from a candidate with kept registers (the
stack of the visit and the registers of the vertex test), and each visit passes only a region of
the tour (`PositionDescent.Below`). One procedure serves all of them, so its specification
(`PositionDescent.visEdgeSpec`) reads the kept values from the global registers it is called
with, and its budget from the node there and its first argument (`PositionDescent.nodeNeed`): a
visit of a low region then pays only for the row procedures of that region. This file states the
specifications of the procedures of a visit and the facts about the layout of a visit that their
proofs share; `CappedDescentVisit.lean` proves them for the capped descent.

## Main definitions

* `PositionDescent.visEdgeSpec`: the specification of the edge procedure of the visits.
* `PositionDescent.stopSpec`, `phaseSpec`, `actSpec`: the stop test, the phase of the vertex test
  and its action.
* `PositionDescent.visitSpec`: the specification of a visit with an action `F`.
* `phaseAct`: the action of a phase of the vertex test.

## Main results

* `PositionDescent.stopSpec_holdsAt`, `phaseSpec_holdsAt`, `actSpec_holdsAt`: the stop test and
  the phases meet their specifications.
* `visR_kept`, `elim_of_kept`, `visR_write`, `visR_block`: the layout of a visit keeps its values,
  its stack can be written, and the action replaces the block of the vertex test.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour

namespace PositionDescent

variable {ρ σ : Type}

variable (D : PositionDescent ρ ℕ) (root : ρ) in
/-- **The specification of the edge procedure of the visits.** On `[k, i]` at a legal state `z`
in the layout `CtxRb` with the kept registers `X` holding the values of the global registers
themselves, below `2 ^ u`: the postcondition of the edge procedure
(`Turing.CounterProgram.WithCalls.Tour.EdgeOK`) in that layout, so the kept registers keep their
values (`CtxRb` fixes them in every outcome), and the budget of the node in the register `node`
(`PositionDescent.heldNode`) for the step (`k ≠ 1`) or the predecessor step (`k = 1`)
(`PositionDescent.nodeNeed`) plus the frame of the edge procedure. -/
noncomputable def visEdgeSpec (Lb : ℕ → Prop) (Lg cur ctx v : ℕ) (X : ℕ → Prop)
    (u node B K : ℕ) (nRow nRoute : List Record → ℕ → ℕ) : Spec where
  pre _ g args := (∀ j, X j → g.getD j 0 < 2 ^ u) ∧ ∃ k i z, args = [k, i] ∧
    EdgeR (CtxRb Lg cur node ctx v X (g.getD · 0)) node (D.pk root B) g z ∧ D.Legal root Lb z ∧
    (k ≤ 5 ∨ k = 8) ∧ (k = 1 → i < nc z.2) ∧ i ≤ nc z.2
  post _ g args := EdgeOK (D.tour root) (EdgeR (CtxRb Lg cur node ctx v X (g.getD · 0)) node
    (D.pk root B)) (EdgeRb (CtxRb Lg cur node ctx v X (g.getD · 0)) node) .start (.done []) port
    (args.getD 0 0) (args.getD 1 0) g
  need _ g args := width [B + K + 8, B + K + 8] + 1 +
    D.nodeNeed nRow nRoute (D.heldNode root B node g) (args.getD 0 0)

/-- The budget of the edge procedure of the visits at registers that hold the packing of a node
`k` is that of `k` for its first argument. -/
theorem visEdgeSpec_need {D : PositionDescent ρ ℕ} {root : ρ} {Lb : ℕ → Prop}
    {Lg cur node ctx v u B K p : ℕ} {X : ℕ → Prop} {nRow nRoute : List Record → ℕ → ℕ}
    (hB : 7 ≤ B) {g args : List ℕ} {k : Node} (h : g.getD node 0 = D.pk root B k) :
    (D.visEdgeSpec root Lb Lg cur ctx v X u node B K nRow nRoute).need p g args =
      width [B + K + 8, B + K + 8] + 1 + D.nodeNeed nRow nRoute k (args.getD 0 0) := by
  simp only [visEdgeSpec, heldNode_eq hB h]

variable (D : PositionDescent ρ σ) (root : ρ) in
/-- **The specification of the stop test** (`stopBody`) on `[m]`, at global registers of width
at most `G` whose node register holds the packing of a node `k`, below `2 ^ s` as `m` is: the
registers stay, and the value is `stopAt m k`. -/
def stopSpec (node B s G : ℕ) : Spec where
  pre _ g args := width g ≤ G ∧ ∃ m k, args = [m] ∧ m < 2 ^ s ∧ g.getD node 0 = D.pk root B k ∧
    D.pk root B k < 2 ^ s
  post _ g args g' v := g' = g ∧ ∀ k, g.getD node 0 = D.pk root B k →
    v = (stopAt (args.getD 0 0) k).toNat
  need _ _ _ := 0

/-- **The stop test meets its specification** (`stopSpec`), by `PositionDescent.stop_triple`. -/
theorem stopSpec_holdsAt {D : PositionDescent ρ σ} {root : ρ} {P : WithCalls} {w : List Bool}
    {W G node B s idrop St : ℕ} (hB : 7 ≤ B) (hdrop : PrimComputes P idrop Nums.drop)
    (hW : 5 * (2 * s + 1) ≤ W) (hSt : P.body St = stopBody node B idrop) (g args : List ℕ) :
    (D.stopSpec root node B s G).HoldsAt P w W G St g args := by
  intro hpre
  obtain ⟨hg, m, k, rfl, hm, hnode, hpk⟩ := hpre
  rw [hSt]
  refine (stop_triple (n := 0) hB hdrop hW hg hnode hpk hm).conseq (fun _ h => h)
    fun x ⟨h1, h2⟩ => ⟨h1, fun k' hk' => ?_⟩
  obtain rfl := pk_injective hB (hnode.symm.trans hk')
  exact h2

end PositionDescent

/-! ### The phase of the vertex test at an endpoint -/

section Phase

open Cslib.Catalytic PositionDescent

/-- **The specification of the phase procedure** of the vertex test with the indices `ix`, on
`[p, x]` with a phase `p < 64` and a value `x`, at global registers below `2 ^ K` whose width fits
`G` and that hold the block of a catalytic state `T` from `ix.base` on: the block of the state
after phase `p` with the visited value `x` replaces it, and the value is the bit of the phase. -/
def phaseSpec (ix : VertexEqIndex) (Bv n₀ K G : ℕ) : Spec where
  pre _ g args := (∃ (p : Fin 64) (x : ℕ), args = [p.val, x] ∧ x < 2 ^ K) ∧ (∀ y ∈ g, y < 2 ^ K) ∧
    g.length * (2 * K + 1) ≤ G ∧ ∃ (T : VertexCatState Bv n₀) (l r : List ℕ),
      l.length = ix.base ∧ g = l ++ (visBlock Bv n₀ T ++ r)
  post _ g args g' v := ∀ (p : Fin 64) (T : VertexCatState Bv n₀) (l r : List ℕ),
    args.getD 0 0 = p.val → l.length = ix.base → g = l ++ (visBlock Bv n₀ T ++ r) →
    g' = l ++ (visBlock Bv n₀ ((vertexEqProc Bv n₀).step p (args.getD 1 0) (T, 0)).1 ++ r) ∧
      v = ((vertexEqProc Bv n₀).step p (args.getD 1 0) (T, 0)).2.val
  need _ _ args := width [args.getD 0 0, 0, 1, 0] + 1

/-- **The phase procedure meets its specification** (`phaseSpec`), with the passes and the key test
of the vertex test at their indices: `Cslib.Catalytic.vertexPhaseBody_triple` at each split of the
global registers, which agree since runs are deterministic. -/
theorem phaseSpec_holdsAt {P : WithCalls} {w : List Bool} {W G : ℕ} (ix : VertexEqIndex)
    {Bv n₀ K ph : ℕ} (hK : vertexCatBits Bv n₀ < K) (hW : 14 * (2 * K + 1) ≤ W)
    (hs₁ : P.body ix.sweep₁ = sweepBody ix.stage₁) (hs₂ : P.body ix.sweep₂ = sweepBody ix.stage₂)
    (hk : P.body ix.key = keyBody (ix.base + 4) (ix.base + 3))
    (hph : P.body ph = vertexPhaseBody ix) (g args : List ℕ) :
    (phaseSpec ix Bv n₀ K G).HoldsAt P w W G ph g args := by
  intro hpre
  obtain ⟨⟨p, x, rfl, hx⟩, hgK, hG, T₀, l₀, r₀, hl₀, rfl⟩ := hpre
  have key : ∀ (T : VertexCatState Bv n₀) (l r : List ℕ), l.length = ix.base →
      l₀ ++ (visBlock Bv n₀ T₀ ++ r₀) = l ++ (visBlock Bv n₀ T ++ r) →
      P.Triple w W G (width [p.val, 0, 1, 0] + 1)
        (· = (l₀ ++ (visBlock Bv n₀ T₀ ++ r₀), [p.val, x])) (vertexPhaseBody ix) fun z =>
        z.1 = l ++ (visBlock Bv n₀ ((vertexEqProc Bv n₀).step p x (T, 0)).1 ++ r) ∧
          z.2.getD 0 0 = ((vertexEqProc Bv n₀).step p x (T, 0)).2.val := by
    intro T l r hl he
    rw [he] at hgK hG ⊢
    simp only [List.length_append, visBlock_length] at hG
    exact vertexPhaseBody_triple ix hl hK (fun y hy => hgK y (by simp [hy]))
      (fun y hy => hgK y (by simp [hy])) (by rw [Nat.add_assoc]; exact hG) hW hs₁ hs₂ hk p hx
      le_rfl T
  rw [hph]
  refine (Triple.forall_post (T₀, l₀, r₀) (Q := fun (i : VertexCatState Bv n₀ ×
      List ℕ × List ℕ) z => i.2.1.length = ix.base →
      l₀ ++ (visBlock Bv n₀ T₀ ++ r₀) = i.2.1 ++ (visBlock Bv n₀ i.1 ++ i.2.2) →
      z.1 = i.2.1 ++ (visBlock Bv n₀ ((vertexEqProc Bv n₀).step p x (i.1, 0)).1 ++ i.2.2) ∧
        z.2.getD 0 0 = ((vertexEqProc Bv n₀).step p x (i.1, 0)).2.val) fun i => ?_).conseq
    (fun _ h => h) fun z hz p' T l r hp hl he => ?_
  · by_cases hc : i.2.1.length = ix.base ∧
        l₀ ++ (visBlock Bv n₀ T₀ ++ r₀) = i.2.1 ++ (visBlock Bv n₀ i.1 ++ i.2.2)
    · exact (key i.1 i.2.1 i.2.2 hc.1 hc.2).conseq (fun _ h => h) fun _ h _ _ => h
    · exact (key T₀ l₀ r₀ hl₀ rfl).conseq (fun _ h => h) fun _ _ h₁ h₂ => absurd ⟨h₁, h₂⟩ hc
  · obtain rfl : p' = p := Fin.ext hp.symm
    exact hz (T, l, r) hl he

/-- **The specification of the action of the visits** (`actBody cur ph`) on `[p, 0]`: the phase
`p` at the cursor in register `cur`, as the phase procedure specifies it (`phaseSpec`). -/
def actSpec (ix : VertexEqIndex) (Bv n₀ K G cur : ℕ) : Spec where
  pre _ g args := (∃ p : Fin 64, args = [p.val, 0]) ∧
    (phaseSpec ix Bv n₀ K G).pre 0 g [args.getD 0 0, g.getD cur 0]
  post _ g args := (phaseSpec ix Bv n₀ K G).post 0 g [args.getD 0 0, g.getD cur 0]
  need _ g args :=
    2 * (2 * K + 1) + 1 + (phaseSpec ix Bv n₀ K G).need 0 g [args.getD 0 0, g.getD cur 0]

/-- **The action meets its specification** (`actSpec`) if its phase procedure `ph` meets
`phaseSpec` (`act_triple`). -/
theorem actSpec_holdsAt {P : WithCalls} {w : List Bool} {W G : ℕ} (ix : VertexEqIndex)
    {Bv n₀ K cur ph A : ℕ} (hK : vertexCatBits Bv n₀ < K) (hW : 2 * (2 * K + 1) ≤ W)
    (hph : ∀ g args, (phaseSpec ix Bv n₀ K G).HoldsAt P w W G ph g args)
    (hA : P.body A = actBody cur ph) (g args : List ℕ) :
    (actSpec ix Bv n₀ K G cur).HoldsAt P w W G A g args := by
  intro hpre
  obtain ⟨⟨p, rfl⟩, hpre⟩ := hpre
  have hc := (hph g [p.val, g.getD cur 0]).call hpre
  obtain ⟨⟨p', x, hpx, hx⟩, hgK, hG, T, l, r, hl, hg⟩ := hpre
  simp only [List.getD_cons_zero, List.cons.injEq, and_true] at hpx
  rw [← hpx.2] at hx
  have hp := phase_lt_two_pow hK.le p
  have h2 : 2 ≤ 2 ^ K := lt_of_le_of_lt (by omega) (phase_lt_two_pow hK.le 2)
  rw [hA]
  refine act_triple (sL := K) hW ((Small.width_le ⟨le_rfl, hgK⟩).trans hG) rfl hp hx hc
    (fun g' v hq => ?_) le_rfl
  obtain ⟨rfl, rfl⟩ := hq p T l r (by simp) hl hg
  refine ⟨le_trans (Small.width_le ⟨le_of_eq ?_, fun y hy => ?_⟩) hG,
    lt_of_lt_of_le (ZMod.val_lt _) h2⟩
  · simp [hg, visBlock_length]
  · simp only [List.mem_append] at hy
    rcases hy with hy | hy | hy
    · exact hgK y (by simp [hg, hy])
    · exact vertexBlock_ofState_lt hK _ (Nat.two_pow_pos K) y hy
    · exact hgK y (by simp [hg, hy])

/-- **The action of a phase** on a catalytic state at the vertex `x`: the step of the phase
`t % 64` of the vertex test, with its bit as a number. -/
def phaseAct (Bv n₀ t x : ℕ) (T : VertexCatState Bv n₀) : VertexCatState Bv n₀ × ℕ :=
  (((vertexEqProc Bv n₀).step ⟨t % 64, Nat.mod_lt _ (by norm_num)⟩ x (T, 0)).1,
    ((vertexEqProc Bv n₀).step ⟨t % 64, Nat.mod_lt _ (by norm_num)⟩ x (T, 0)).2.val)

theorem phaseAct_val {Bv n₀ x : ℕ} (ph : Fin 64) (T : VertexCatState Bv n₀) :
    phaseAct Bv n₀ ph.val x T = (((vertexEqProc Bv n₀).step ph x (T, 0)).1,
      ((vertexEqProc Bv n₀).step ph x (T, 0)).2.val) := by
  simp only [phaseAct, Nat.mod_eq_of_lt ph.isLt]

theorem phaseAct_snd_lt {Bv n₀ t x : ℕ} (T : VertexCatState Bv n₀) :
    (phaseAct Bv n₀ t x T).2 < 2 :=
  ZMod.val_lt (n := 2) _

end Phase

/-! ### The layout of the visits -/

section VisitLayout

open Cslib.Catalytic PositionDescent

variable {ρ : Type} {D : PositionDescent ρ ℕ} {root : ρ}
  {B Lg cur node ctx v vis base Bv n₀ s : ℕ} {T : VertexCatState Bv n₀} {g : List ℕ} {z : ℕ × Node}

/-- The layout of a visit is the layout with the kept values read from the registers. -/
theorem visR_kept (h : visR D root B Lg cur node ctx v vis base Bv n₀ s T g z) :
    EdgeR (CtxRb Lg cur node ctx v (visKept vis base) (g.getD · 0)) node (D.pk root B) g z :=
  ⟨h.1.getD_self, h.2⟩

/-- Registers whose kept values are those of registers in the layout of a visit are in it. -/
private theorem visR_of_kept {g' : List ℕ} {y : ℕ × Node}
    (h : visR D root B Lg cur node ctx v vis base Bv n₀ s T g z)
    (h' : EdgeR (CtxRb Lg cur node ctx v (visKept vis base) (g.getD · 0)) node (D.pk root B) g'
      y) : visR D root B Lg cur node ctx v vis base Bv n₀ s T g' y :=
  ⟨h.1.of_self h'.1, h'.2⟩

/-- The outcome of a step or a predecessor in the layout with the kept values of the registers
is one in the layout of the visit. -/
theorem elim_of_kept {g' : List ℕ} {v' : ℕ} {o : Option (ℕ × Node)}
    (hR : visR D root B Lg cur node ctx v vis base Bv n₀ s T g z)
    (h : o.elim (g' = g ∧ v' = 0) fun y =>
      EdgeR (CtxRb Lg cur node ctx v (visKept vis base) (g.getD · 0)) node (D.pk root B) g' y ∧
        v' = 1) :
    o.elim (g' = g ∧ v' = 0) fun y => visR D root B Lg cur node ctx v vis base Bv n₀ s T g' y ∧
      v' = 1 := by
  cases o with
  | none => exact h
  | some y => exact ⟨visR_of_kept hR h.1, h.2⟩

/-- The kept values of a visit are below `2 ^ t` if its stack is and `vertexCatBits Bv n₀ < t`. -/
theorem visVals_lt {t : ℕ} (hK : vertexCatBits Bv n₀ < t) (hs : s < 2 ^ t) (j : ℕ) :
    visVals vis base s (visBlock Bv n₀ T) j < 2 ^ t := by
  unfold visVals
  by_cases hj : j = vis
  · subst hj
    rw [Function.update_self]
    exact hs
  · rw [Function.update_of_ne hj]
    exact Small.getD_lt (c := 12) ⟨by simp [visBlock_length],
      vertexBlock_ofState_lt hK T (Nat.two_pow_pos t)⟩ _

/-- **Writing the stack** of a visit keeps its layout, with the new stack. -/
theorem visR_write (h : visR D root B Lg cur node ctx v vis base Bv n₀ s T g z)
    (hvL : vis < Lg) (hvc : vis ≠ cur) (hvr : vis ≠ ctx) (hvn : vis ≠ node) (s' : ℕ) :
    visR D root B Lg cur node ctx v vis base Bv n₀ s' T (write g vis s') z := by
  have h1 := h.1.write_kept (.inl rfl) hvL hvc hvr (u := s')
  rw [visVals, Function.update_idem] at h1
  exact ⟨h1, by rw [getD_write_ne (Ne.symm hvn), h.2]⟩

/-- **The action at a visit** replaces the block of the vertex test: the registers in the layout
of a visit split around the block, and the registers with the block of `T'` are in the layout
with `T'`. -/
theorem visR_block (h : visR D root B Lg cur node ctx v vis base Bv n₀ s T g z)
    (hL : base + 12 ≤ Lg) (hvis : vis < base ∨ base + 12 ≤ vis) (hc : cur < base ∨ base + 12 ≤ cur)
    (hr : ctx < base ∨ base + 12 ≤ ctx) (hn : node < base ∨ base + 12 ≤ node) :
    (g.take base).length = base ∧ g = g.take base ++ (visBlock Bv n₀ T ++ g.drop (base + 12)) ∧
      ∀ T' : VertexCatState Bv n₀, visR D root B Lg cur node ctx v vis base Bv n₀ s T'
        (g.take base ++ (visBlock Bv n₀ T' ++ g.drop (base + 12))) z := by
  have hg := h.1.block_eq (visBlock_length T) hL hvis
  have hl : (g.take base).length = base := by
    rw [List.length_take_of_le (by rw [h.1.1.1]; omega)]
  refine ⟨hl, hg, fun T' => ?_⟩
  rw [hg] at h
  exact ⟨h.1.block_set hl (visBlock_length T) (visBlock_length T') hvis hc hr, by
    rw [getD_block_out hl (visBlock_length T) (visBlock_length T') fun h' => by omega, h.2]⟩

end VisitLayout

/-! ### The specification of the visit procedure -/

namespace PositionDescent

open Cslib.Catalytic

variable {ρ : Type}

/-- The records and the group of the route whose candidate a node is: `chosen rs ℓ e` is a
candidate of the group `ℓ`, `walk rs (ℓ + 1) o` one of the group `ℓ`. -/
def candGroup : Node → List Record × ℕ
  | .chosen rs ℓ _ => (rs, ℓ)
  | .walk rs ℓ _ => (rs, ℓ - 1)
  | k => (k.records, 0)

theorem candGroup_candNode (rs : List Record) (ℓ t : ℕ) :
    candGroup (candNode rs ℓ t) = (rs, ℓ) := by
  unfold candNode
  split <;> rfl

theorem below_candNode (rs : List Record) (ℓ t : ℕ) : Below rs ℓ (candNode rs ℓ t) := by
  unfold candNode
  split
  · exact .inl ⟨rfl, le_rfl⟩
  · exact .inl ⟨rfl, by omega⟩

variable (D : PositionDescent ρ ℕ) (root : ρ) in
/-- **The specification of the visit procedure** on `[m, a, 0]` with an action `a < aB`, at a legal
candidate `z₀` of the group `ℓ` of the row of `rs` (`PositionDescent.candGroup`, `m` the number of
records), held in the layout of a visit with a stack `s` and a catalytic state `T`, if the run from
`z₀` meets a stop or ends within `N` steps with `(s + 1) * b ^ (N + 1) ≤ V`: the visit acts by the
action `F a` at the first stop `y`, which gives the catalytic state `(F a y.1 T).1` and the value
`(F a y.1 T).2`, and returns that value plus one, or returns `0`, and restores the layout
(`Turing.CounterProgram.WithCalls.Tour.visit_triple`). Its budget is the frame of the visit and the
budget `nr rs ℓ` of its calls, for the group of the node in the register `node`
(`PositionDescent.heldNode`). The domain is wider than the candidates: `candGroup` sends any
other node to the group `0` of its records, so a legal state of another kind with a stop or an end
of the run is also admitted, such as a pop, whose run stops at step `0`. -/
noncomputable def visitSpec (Lb : ℕ → Prop) (B Lg cur node ctx v vis base Bv n₀ b V sL aB : ℕ)
    (F : ℕ → ℕ → VertexCatState Bv n₀ → VertexCatState Bv n₀ × ℕ)
    (nr : List Record → ℕ → ℕ) : Spec where
  pre _ g args := ∃ (a s : ℕ) (T : VertexCatState Bv n₀) (z₀ ye : ℕ × Node) (N : ℕ),
    args = [(candGroup z₀.2).1.length, a, 0] ∧ (candGroup z₀.2).1.length < 2 ^ sL ∧
    a < aB ∧ visR D root B Lg cur node ctx v vis base Bv n₀ s T g z₀ ∧ D.Legal root Lb z₀ ∧
    Below (candGroup z₀.2).1 (candGroup z₀.2).2 z₀.2 ∧ (D.tour root).stepN N z₀ = some ye ∧
    (stopAt (candGroup z₀.2).1.length ye.2 = true ∨ (D.tour root).step ye = none) ∧
    (s + 1) * b ^ (N + 1) ≤ V
  post _ g args g' r := ∀ (s : ℕ) (T : VertexCatState Bv n₀) (z₀ : ℕ × Node),
    visR D root B Lg cur node ctx v vis base Bv n₀ s T g z₀ →
    (∃ k y, (D.tour root).stepN k z₀ = some y ∧ stopAt (args.getD 0 0) y.2 = true ∧
      (∀ j < k, ∀ y', (D.tour root).stepN j z₀ = some y' → stopAt (args.getD 0 0) y'.2 = false) ∧
      visR D root B Lg cur node ctx v vis base Bv n₀ s (F (args.getD 1 0) y.1 T).1 g' z₀ ∧
      r = (F (args.getD 1 0) y.1 T).2 + 1) ∨
    ((∀ j y', (D.tour root).stepN j z₀ = some y' → stopAt (args.getD 0 0) y'.2 = false) ∧
      visR D root B Lg cur node ctx v vis base Bv n₀ s T g' z₀ ∧ r = 0)
  need _ g _ := 8 * (2 * sL + 1) + 1 + nr (candGroup (D.heldNode root B node g)).1
    (candGroup (D.heldNode root B node g)).2

/-- The budget of the visit procedure at registers that hold the packing of a node `k` is that of
the group of `k`. -/
theorem visitSpec_need {D : PositionDescent ρ ℕ} {root : ρ} {Lb : ℕ → Prop}
    {B Lg cur node ctx v vis base Bv n₀ b V sL aB p : ℕ} {nr : List Record → ℕ → ℕ}
    {F : ℕ → ℕ → VertexCatState Bv n₀ → VertexCatState Bv n₀ × ℕ}
    (hB : 7 ≤ B) {g args : List ℕ} {k : Node} (h : g.getD node 0 = D.pk root B k) :
    (D.visitSpec root Lb B Lg cur node ctx v vis base Bv n₀ b V sL aB F nr).need p g args =
      8 * (2 * sL + 1) + 1 + nr (candGroup k).1 (candGroup k).2 := by
  simp only [visitSpec, heldNode_eq hB h]

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
