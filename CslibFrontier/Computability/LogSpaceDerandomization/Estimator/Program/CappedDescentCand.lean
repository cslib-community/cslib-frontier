/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedDescentInduction

/-!
# The specification of the visit of a candidate

The vertex test that compares two candidates of a route calls the visit of a candidate
(`PositionDescent.candEqBody`) with each phase. Its specification (`PositionDescent.candEqSpec`)
asks for the walk node of the route in the layout of the visits, with the registers of the vertex
test for a catalytic state `T` as a block of the global registers, and for runs from the nodes of
the candidates of both sides that stop within a number of steps that the stack of the visits
affords (`PositionDescent.CandAt`). The procedure then acts by the phase at the stop of its side
(`PositionDescent.candEq_visit`).

The visit of a candidate calls the visit procedure at the node of the candidate, at the rank of
the group of the route (`PositionDescent.procMeasure`), so it meets its specification once the
visit procedure meets its own at the smaller values of the measure (`candEq_step`).
The comparison of the two candidates (`Cslib.Catalytic.vertexEqLeafBody`,
`PositionDescent.testSpec`) calls the visit of a candidate at the same rank and an earlier kind, so
it meets its specification once the visit of a candidate meets its own (`test_step`).

## Main definitions

* `PositionDescent.CandAt`: the state of the global registers at which the visit of a candidate
  runs.
* `PositionDescent.candEqSpec`: the specification of the visit of a candidate.
* `PositionDescent.testSpec`: the specification of the comparison of two candidates.

## Main results

* `PositionDescent.candEq_step`: the step of the induction for the visit of a candidate.
* `PositionDescent.test_step`: the step of the induction for the comparison of two candidates.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour
  Cslib.Catalytic

namespace PositionDescent

variable {ρ : Type}

/-- The endpoint of a side: `e.1` for side `0`, `e.2` for side `1`. -/
abbrev sideEnd (e : ℕ × ℕ) (side : ℕ) : ℕ := if side = 0 then e.1 else e.2

variable (D : PositionDescent ρ ℕ) (root : ρ) (Lb : ℕ → Prop)
  (B Lg cur node ctx v vis base Bv n₀ b V sK sF : ℕ) in
/-- **The state of a visit of a candidate** at the global registers `g`, on `u`: they are
`pre ++ visBlock T ++ post` with the block of the vertex test at `base`, and in the layout of the
visits with the stack `s` at the legal walk node `walk rs ℓ o`, for every block. The nodes of the
candidates of both sides `0` and `1` are legal, their runs stop first at the cursors
`sideEnd e side` after `k` steps with `(s + 1) * b ^ (k + 1) ≤ V`, and the numbers of the frame are
below `2 ^ sF`. -/
def CandAt (u : ℕ) (g : List ℕ) (T : VertexCatState Bv n₀) (pre post : List ℕ) (x : ℕ)
    (rs : List Record) (ℓ o : ℕ) (e : ℕ × ℕ) (s : ℕ) : Prop :=
  g = pre ++ (visBlock Bv n₀ T ++ post) ∧ pre.length = base ∧
    (∀ T', visR D root B Lg cur node ctx v vis base Bv n₀ s T' (pre ++ (visBlock Bv n₀ T' ++ post))
      (x, .walk rs ℓ o)) ∧ D.Legal root Lb (x, .walk rs ℓ o) ∧
    (∀ side < 2, D.Legal root Lb (x, candNode rs ℓ (sideCode u side))) ∧ u < 2 ^ sK ∧
    (∀ side < 2, sideCode u side < 2 ^ sF) ∧ ℓ < 2 ^ sF ∧ o < 2 ^ sF ∧ rs.length < 2 ^ sF ∧
    ∀ side < 2, ∃ k kₛ, (D.tour root).stepN k (x, candNode rs ℓ (sideCode u side)) =
      some (sideEnd e side, kₛ) ∧
      stopAt rs.length kₛ = true ∧ (∀ j < k, ∀ y, (D.tour root).stepN j
        (x, candNode rs ℓ (sideCode u side)) = some y → stopAt rs.length y.2 = false) ∧
      (s + 1) * b ^ (k + 1) ≤ V

open scoped Classical in
variable (D : PositionDescent ρ ℕ) (root : ρ) (Lb : ℕ → Prop) in
/-- **The specification of the visit of a candidate** on `[u, p % 2, p]` for a phase `p`, at the
state `PositionDescent.CandAt`: the block of the state after phase `p` at the stop of the side
`p % 2` replaces the block of `T`, and the value is the bit of the phase. Its budget is its frame
and that of the visit procedure at the group `ℓ` of the walk node. -/
noncomputable def candEqSpec (B Lg cur node ctx v vis base Bv n₀ b V sK sF sL : ℕ)
    (nr : List Record → ℕ → ℕ) : Spec where
  pre _ g args := ∃ (u : ℕ) (ph : Fin 64) (T : VertexCatState Bv n₀) (pre post : List ℕ) (x : ℕ)
    (rs : List Record) (ℓ o : ℕ) (e : ℕ × ℕ) (s : ℕ), args = [u, ph.val % 2, ph.val] ∧
    D.CandAt root Lb B Lg cur node ctx v vis base Bv n₀ b V sK sF u g T pre post x rs ℓ o e s
  post _ g args g' r := ∀ (u : ℕ) (ph : Fin 64) (T : VertexCatState Bv n₀) (pre post : List ℕ)
    (x : ℕ) (rs : List Record) (ℓ o : ℕ) (e : ℕ × ℕ) (s : ℕ),
    args = [u, ph.val % 2, ph.val] →
    D.CandAt root Lb B Lg cur node ctx v vis base Bv n₀ b V sK sF u g T pre post x rs ℓ o e s →
    g' = pre ++ (visBlock Bv n₀ ((vertexEqProc Bv n₀).step ph (sideEnd e (ph.val % 2)) (T, 0)).1 ++
      post) ∧ r = ((vertexEqProc Bv n₀).step ph (sideEnd e (ph.val % 2)) (T, 0)).2.val
  need _ g _ := 16 * (2 * sF + 1) + 1 + (8 * (2 * sL + 1) + 1 +
    match D.heldNode root B node g with
    | .walk rs ℓ _ => nr rs ℓ
    | _ => 0)

open scoped Classical in
variable (D : PositionDescent ρ ℕ) (root : ρ) (Lb : ℕ → Prop) in
/-- **The specification of the comparison of two candidates** (`Cslib.Catalytic.vertexEqLeafBody`)
on `[u]`, at the state `PositionDescent.CandAt` with endpoints `e.1`, `e.2` below `2 ^ n₀`: the
registers stay and the value is whether the endpoints of the two sides are equal. Its budget is
its frame and that of the visit of a candidate. -/
noncomputable def testSpec (B Lg cur node ctx v vis base Bv n₀ b V sK sF sL : ℕ)
    (nr : List Record → ℕ → ℕ) : Spec where
  pre _ g args := ∃ (u : ℕ) (T : VertexCatState Bv n₀) (pre post : List ℕ) (x : ℕ)
    (rs : List Record) (ℓ o : ℕ) (e : ℕ × ℕ) (s : ℕ), args = [u] ∧
    D.CandAt root Lb B Lg cur node ctx v vis base Bv n₀ b V sK sF u g T pre post x rs ℓ o e s ∧
    e.1 < 2 ^ n₀ ∧ e.2 < 2 ^ n₀
  post _ g args g' r := ∀ (u : ℕ) (T : VertexCatState Bv n₀) (pre post : List ℕ) (x : ℕ)
    (rs : List Record) (ℓ o : ℕ) (e : ℕ × ℕ) (s : ℕ), args = [u] →
    D.CandAt root Lb B Lg cur node ctx v vis base Bv n₀ b V sK sF u g T pre post x rs ℓ o e s →
    e.1 < 2 ^ n₀ ∧ e.2 < 2 ^ n₀ → g' = g ∧ r = if e.1 = e.2 then 1 else 0
  need _ g args := width [args.getD 0 0, 0, 1, 0] + 1 +
    (D.candEqSpec root Lb B Lg cur node ctx v vis base Bv n₀ b V sK sF sL nr).need 0 g []

variable {D : PositionDescent ρ ℕ} {root : ρ} {Lb : ℕ → Prop}
  {B Lg cur node ctx v vis base Bv n₀ b V sK sF sL : ℕ} {nr : List Record → ℕ → ℕ}
  {P : WithCalls} {w : List Bool} {W G : ℕ} {a : DescentIdx} {sel : ℕ → Spec}
  {kind : ℕ → ProcKind} {budget : ρ → ℕ}

/-- The state of a visit of a candidate is in the layout of its context. -/
theorem CandAt.ctx_eq {u : ℕ} {g : List ℕ} {T : VertexCatState Bv n₀} {pre post : List ℕ} {x : ℕ}
    {rs : List Record} {ℓ o : ℕ} {e : ℕ × ℕ} {s : ℕ}
    (h : D.CandAt root Lb B Lg cur node ctx v vis base Bv n₀ b V sK sF u g T pre post x rs ℓ o e
      s) : g.getD ctx 0 = v := by
  rw [h.1]
  exact (h.2.2.1 T).1.2.1

/-- The visit of a candidate is specified only at its context. -/
theorem candEqSpec_ctx {p : ℕ} {g args : List ℕ}
    (h : (D.candEqSpec root Lb B Lg cur node ctx v vis base Bv n₀ b V sK sF sL nr).pre p g args) :
    g.getD ctx 0 = v := by
  obtain ⟨u, ph, T, pre, post, x, rs, ℓ, o, e, s, -, hc⟩ := h
  exact CandAt.ctx_eq hc

/-- The comparison of two candidates is specified only at its context. -/
theorem testSpec_ctx {p : ℕ} {g args : List ℕ}
    (h : (D.testSpec root Lb B Lg cur node ctx v vis base Bv n₀ b V sK sF sL nr).pre p g args) :
    g.getD ctx 0 = v := by
  obtain ⟨u, T, pre, post, x, rs, ℓ, o, e, s, -, hc, -⟩ := h
  exact CandAt.ctx_eq hc

/-- The global registers in the layout of a visit at a legal state are below `2 ^ sK`. -/
private theorem visR_small {s : ℕ} {T : VertexCatState Bv n₀} {g : List ℕ} {z : ℕ × Node}
    (hK : vertexCatBits Bv n₀ < sK) (hPK : ∀ {x}, Lb x → x < 2 ^ sK) (hvK : v < 2 ^ sK)
    (hVK : V ≤ 2 ^ sK) (hpkb : ∀ {k}, D.NodeLegal root k → D.pk root B k < 2 ^ sK) (hsV : s < V)
    (hR : visR D root B Lg cur node ctx v vis base Bv n₀ s T g z) (hz : D.Legal root Lb z) :
    Small Lg sK g :=
  capLayout_small hR (hPK hz.1) (hpkb hz.2) hvK fun j _ => visVals_lt hK (hsV.trans_le hVK) j

/-- The stack of the visits at the state of a visit of a candidate is below `V`. -/
private theorem CandAt.stack_lt {u : ℕ} {g : List ℕ} {T : VertexCatState Bv n₀} {pre post : List ℕ}
    {x : ℕ} {rs : List Record} {ℓ o : ℕ} {e : ℕ × ℕ} {s : ℕ} (hb : 1 ≤ b)
    (h : D.CandAt root Lb B Lg cur node ctx v vis base Bv n₀ b V sK sF u g T pre post x rs ℓ o e
      s) : s < V := by
  obtain ⟨k, -, -, -, -, hV⟩ := h.2.2.2.2.2.2.2.2.2.2 0 (by norm_num)
  nlinarith [Nat.one_le_pow (k + 1) b hb]

/-- **The step of the induction for the visit of a candidate** `cq`, with the body
`candEqBody a B unpair vp`: it meets `candEqSpec` if the visit procedure `vp`, which meets
`visitSpec` under `Spec.pick sel`, meets it at the smaller values of the measure. The visit runs at
the rank of the group of the route, below the visit of a candidate (`candEq_visit`). -/
theorem candEq_step {unpair vp cq : ℕ} (hB : 7 ≤ B) (hW : 16 * (2 * sK + 1) ≤ W)
    (hsF : sF ≤ sK) (hsF₀ : 6 ≤ sF) (hsFL : sF ≤ sL) (hb : 1 ≤ b)
    (hnth : PrimComputes P a.nth Nums.nth) (hdrop : PrimComputes P a.drop Nums.drop)
    (hcons : PrimComputes P a.cons Nums.cons)
    (hunpair : PrimComputes P unpair sideCode)
    (hvis : vis < base ∨ base + 12 ≤ vis) (hcK : ¬ visKept vis base cur)
    (hrK : ¬ visKept vis base ctx) (hnK : ¬ visKept vis base a.node) (hnL : a.node < Lg)
    (hnc : a.node ≠ cur) (hnr : a.node ≠ ctx)
    (hK : vertexCatBits Bv n₀ < sK) (hPK : ∀ {x}, Lb x → x < 2 ^ sK) (hvK : v < 2 ^ sK)
    (hVK : V ≤ 2 ^ sK) (hpkb : ∀ {k}, D.NodeLegal root k → D.pk root B k < 2 ^ sK)
    (hGK : Lg * (2 * sK + 1) ≤ G)
    (hselV : sel vp = D.visitSpec root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sL 64
      (phaseAct Bv n₀) nr)
    (hkV : kind vp = .visit) (hkC : kind cq = .cand)
    (hcq : P.body cq = candEqBody a B unpair vp) (g args : List ℕ)
    (hBel : (Spec.pick sel).Below P w W G (· < ·) (D.procMeasure root budget B a.node kind)
      (D.procMeasure root budget B a.node kind cq g args)) :
    (D.candEqSpec root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF sL nr).HoldsAt P w W G cq
      g args := by
  rintro ⟨u₀, ph₀, T₀, pre₀, post₀, x₀, rs₀, ℓ₀, o₀, e₀, s₀, rfl, hc₀⟩
  have key : ∀ T pre post x rs ℓ o e s,
      D.CandAt root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF u₀ g T pre post x rs ℓ o
        e s →
      P.Triple w W G ((D.candEqSpec root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF sL
          nr).need cq g [u₀, ph₀.val % 2, ph₀.val]) (· = (g, [u₀, ph₀.val % 2, ph₀.val]))
        (P.body cq) fun z => z.1 = pre ++ (visBlock Bv n₀
          ((vertexEqProc Bv n₀).step ph₀ (sideEnd e (ph₀.val % 2)) (T, 0)).1 ++ post) ∧
        z.2.getD 0 0 = ((vertexEqProc Bv n₀).step ph₀ (sideEnd e (ph₀.val % 2)) (T, 0)).2.val := by
    intro T pre post x rs ℓ o e s hc
    have hsV := hc.stack_lt hb
    have h2 : ph₀.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
    obtain ⟨rfl, hpre, hR₀, hz, hz', hu, hF, hℓ, ho, hm, hreach⟩ := hc
    have hheld' : D.heldNode root B a.node (pre ++ (visBlock Bv n₀ T ++ post)) = .walk rs ℓ o :=
      heldNode_eq hB (hR₀ T).2
    simp only [candEqSpec, hheld', hcq]
    refine candEq_visit (S := Spec.pick sel) hB hW hsF hsF₀ hnth hdrop hcons hunpair hpre
      hvis hcK hrK hnK hnL hnc hnr (fun _ _ _ hR hz =>
        (visR_small hK hPK hvK hVK hpkb hsV hR hz).width_le.trans hGK) hpkb e.1 e.2 ph₀ T (hR₀ T)
      hz (hz' _ h2) hu (hF _ h2) hℓ ho hm
      ((hreach _ h2).imp fun _ ⟨kₛ, h⟩ => ⟨kₛ, h.1, h.2.1, h.2.2.1⟩) (fun g' hR' => ?_) le_rfl
    obtain ⟨k, kₛ, hk, hst, -, hV⟩ := hreach _ h2
    have hH : (sel vp).HoldsAt P w W G vp g' [rs.length, ph₀.val, 0] := by
      refine Spec.pick_holdsAt.mp (hBel _ g' _ ?_)
      simp only [procMeasure, hkV, hkC, heldNode_eq hB hR'.2, hheld', routeRank,
        candGroup_candNode]
      exact Prod.Lex.toLex_strictMono <| Prod.mk_lt_mk_of_le_of_lt le_rfl (by norm_num)
    rw [Spec.pick_call, hselV]
    rw [hselV] at hH
    refine ⟨hH, ⟨ph₀.val, s, T, (x, candNode rs ℓ (sideCode u₀ (ph₀.val % 2))),
      (sideEnd e (ph₀.val % 2), kₛ), k, ?_⟩, ?_, fun g'' r h => ?_⟩
    · simp only [candGroup_candNode]
      exact ⟨trivial, hm.trans_le (Nat.pow_le_pow_right (by norm_num) hsFL), ph₀.isLt, hR',
        hz' _ h2, below_candNode rs ℓ _, hk, .inl hst, hV⟩
    · rw [visitSpec_need hB hR'.2, candGroup_candNode]
    · simpa only [List.getD_cons_succ, List.getD_cons_zero, phaseAct_val] using h s T _ hR'
  refine (Triple.forall_post (T₀, pre₀, post₀, x₀, rs₀, ℓ₀, o₀, e₀, s₀, u₀, ph₀)
    (Q := fun (i : VertexCatState Bv n₀ × List ℕ × List ℕ × ℕ × List Record × ℕ × ℕ ×
      (ℕ × ℕ) × ℕ × ℕ × Fin 64) z =>
      [u₀, ph₀.val % 2, ph₀.val] = [i.2.2.2.2.2.2.2.2.2.1, i.2.2.2.2.2.2.2.2.2.2.val % 2,
        i.2.2.2.2.2.2.2.2.2.2.val] →
      D.CandAt root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF i.2.2.2.2.2.2.2.2.2.1 g i.1
        i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.1 i.2.2.2.2.2.2.1 i.2.2.2.2.2.2.2.1
        i.2.2.2.2.2.2.2.2.1 →
      z.1 = i.2.1 ++ (visBlock Bv n₀ ((vertexEqProc Bv n₀).step i.2.2.2.2.2.2.2.2.2.2
        (sideEnd i.2.2.2.2.2.2.2.1 (i.2.2.2.2.2.2.2.2.2.2.val % 2)) (i.1, 0)).1 ++ i.2.2.1) ∧
        z.2.getD 0 0 = ((vertexEqProc Bv n₀).step i.2.2.2.2.2.2.2.2.2.2
          (sideEnd i.2.2.2.2.2.2.2.1 (i.2.2.2.2.2.2.2.2.2.2.val % 2)) (i.1, 0)).2.val)
    fun ⟨T, pre, post, x, rs, ℓ, o, e, s, u, ph⟩ => ?_).conseq (fun _ h => h)
    fun z hz u ph T pre post x rs ℓ o e s hargs hc =>
      hz (T, pre, post, x, rs, ℓ, o, e, s, u, ph) hargs hc
  by_cases hc : [u₀, ph₀.val % 2, ph₀.val] = [u, ph.val % 2, ph.val] ∧
      D.CandAt root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF u g T pre post x rs ℓ o e s
  · obtain ⟨hargs, hc⟩ := hc
    simp only [List.cons.injEq, and_true] at hargs
    obtain ⟨rfl, -, hp⟩ := hargs
    obtain rfl : ph₀ = ph := Fin.ext hp
    exact (key T pre post x rs ℓ o e s hc).conseq (fun _ h => h) fun _ h _ _ => h
  · exact (key T₀ pre₀ post₀ x₀ rs₀ ℓ₀ o₀ e₀ s₀ hc₀).conseq (fun _ h => h)
      fun _ _ h₁ h₂ => absurd ⟨h₁, h₂⟩ hc

/-- **The step of the induction for the comparison of two candidates** `ct`, with the body
`vertexEqLeafBody ix` whose visits are the visits of a candidate `ix.visit`: it meets `testSpec` if
`ix.visit` meets `candEqSpec` at the smaller values of the measure
(`Cslib.Catalytic.vertexEqLeafBody_triple`). -/
theorem test_step {ix : VertexEqIndex} {ct : ℕ} (hB : 7 ≤ B) (hW : 4 * (2 * sK + 1) ≤ W)
    (hb : 1 ≤ b) (hK : vertexCatBits Bv n₀ < sK) (hPK : ∀ {x}, Lb x → x < 2 ^ sK)
    (hvK : v < 2 ^ sK) (hVK : V ≤ 2 ^ sK)
    (hpkb : ∀ {k}, D.NodeLegal root k → D.pk root B k < 2 ^ sK) (hGK : Lg * (2 * sK + 1) ≤ G)
    (hselC : sel ix.visit = D.candEqSpec root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF sL
      nr)
    (hkC : kind ix.visit = .cand) (hkT : kind ct = .test) (hct : P.body ct = vertexEqLeafBody ix)
    (g args : List ℕ)
    (hBel : (Spec.pick sel).Below P w W G (· < ·) (D.procMeasure root budget B a.node kind)
      (D.procMeasure root budget B a.node kind ct g args)) :
    (D.testSpec root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF sL nr).HoldsAt P w W G ct
      g args := by
  rintro ⟨u, T₀, pre₀, post₀, x₀, rs₀, ℓ₀, o₀, e₀, s₀, rfl, hc₀, he₀⟩
  have key : ∀ T pre post x rs ℓ o e s,
      D.CandAt root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF u g T pre post x rs ℓ o e
        s → e.1 < 2 ^ n₀ ∧ e.2 < 2 ^ n₀ →
      P.Triple w W G ((D.testSpec root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF sL
          nr).need ct g [u]) (· = (g, [u])) (P.body ct) fun z =>
        z.1 = g ∧ z.2.getD 0 0 = if e.1 = e.2 then 1 else 0 := by
    intro T pre post x rs ℓ o e s hc he
    have hsV := hc.stack_lt hb
    obtain ⟨rfl, -, hR₀, hz, -, hu, -⟩ := id hc
    have hsm := visR_small hK hPK hvK hVK hpkb hsV (hR₀ T) hz
    have hheld : ∀ T', D.heldNode root B a.node (pre ++ (visBlock Bv n₀ T' ++ post)) =
        .walk rs ℓ o := fun T' => heldNode_eq hB (hR₀ T').2
    have hlen : pre.length + 12 + post.length ≤ Lg := by
      have := hsm.1
      simp only [List.length_append, visBlock_length] at this
      omega
    rw [hct]
    refine vertexEqLeafBody_triple (Bv := 16 * (2 * sF + 1) + 1 + (8 * (2 * sL + 1) + 1 + nr rs ℓ))
      ix hK (fun y hy => hsm.2 y (by simp [hy])) (fun y hy => hsm.2 y (by simp [hy]))
      ((Nat.mul_le_mul_right _ hlen).trans hGK) hW hu he.1 he.2 (fun T' p => ?_)
      (by dsimp only [testSpec, candEqSpec]; rw [hheld]; simp) T
    have hH : (sel ix.visit).HoldsAt P w W G ix.visit (pre ++ (visBlock Bv n₀ T' ++ post))
        [u, p.val % 2, p.val] := by
      refine Spec.pick_holdsAt.mp (hBel _ _ _ ?_)
      simp only [procMeasure, hkC, hkT, hheld]
      exact Prod.Lex.toLex_strictMono <| Prod.mk_lt_mk_of_le_of_lt le_rfl (by norm_num)
    rw [hselC] at hH
    have hc' : D.CandAt root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF u
        (pre ++ (visBlock Bv n₀ T' ++ post)) T' pre post x rs ℓ o e s :=
      ⟨rfl, hc.2.1, hc.2.2.1, hc.2.2.2⟩
    refine ((hH ⟨u, p, T', pre, post, x, rs, ℓ, o, e, s, rfl, hc'⟩).mono
      (by simp only [candEqSpec, hheld]; rfl)).conseq (fun _ h => h)
      fun y hy => hy u p T' pre post x rs ℓ o e s rfl hc'
  refine (Triple.forall_post (T₀, pre₀, post₀, x₀, rs₀, ℓ₀, o₀, e₀, s₀)
    (Q := fun (i : VertexCatState Bv n₀ × List ℕ × List ℕ × ℕ × List Record × ℕ × ℕ ×
      (ℕ × ℕ) × ℕ) z =>
      D.CandAt root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF u g i.1 i.2.1 i.2.2.1
        i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.1 i.2.2.2.2.2.2.1 i.2.2.2.2.2.2.2.1 i.2.2.2.2.2.2.2.2 →
      i.2.2.2.2.2.2.2.1.1 < 2 ^ n₀ ∧ i.2.2.2.2.2.2.2.1.2 < 2 ^ n₀ →
      z.1 = g ∧ z.2.getD 0 0 = if i.2.2.2.2.2.2.2.1.1 = i.2.2.2.2.2.2.2.1.2 then 1 else 0)
    fun ⟨T, pre, post, x, rs, ℓ, o, e, s⟩ => ?_).conseq (fun _ h => h)
    fun z hz u' T pre post x rs ℓ o e s hargs hc he => by
      simp only [List.cons.injEq, and_true] at hargs
      subst hargs
      exact hz (T, pre, post, x, rs, ℓ, o, e, s) hc he
  by_cases hc : D.CandAt root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF u g T pre post x
      rs ℓ o e s ∧ e.1 < 2 ^ n₀ ∧ e.2 < 2 ^ n₀
  · exact (key T pre post x rs ℓ o e s hc.1 hc.2).conseq (fun _ h => h) fun _ h _ _ => h
  · exact (key T₀ pre₀ post₀ x₀ rs₀ ℓ₀ o₀ e₀ s₀ hc₀ he₀).conseq (fun _ h => h)
      fun _ _ h₁ h₂ => absurd ⟨h₁, h₂⟩ hc

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
