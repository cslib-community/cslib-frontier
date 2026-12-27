/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescentRank
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedDescentVisitSpec
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentRowSpec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsTourVisit
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedDescentVisit

/-!
# The measure of the procedures of the capped descent

The procedures of the descent program call each other along the groups of the rows
(`PositionDescent.gRank`), so they meet their specifications by well-founded induction
(`Turing.CounterProgram.WithCalls.Spec.holdsAt`) over a measure that ranks each call by the node
that its node register holds and by the kind of the procedure (`PositionDescent.procMeasure`):

* the edge procedure at a node works at the rank of the node (`PositionDescent.eRank`), and calls
  the row procedures there, which are ranked just below it, and the route of a walk node, at the
  smaller rank of its group (`PositionDescent.gRank_lt_eRank_walk`);
* a visit from a candidate of a group calls the edge procedure only at the nodes below that group
  (`PositionDescent.Below`), which have at most its rank (`PositionDescent.eRank_le_of_below`);
* the stop test, the start test and the action of the visits, with the phases of the vertex test,
  sit below every ranked procedure.

The steps of this induction for the edge procedure and for the visit procedure follow from their
specifications at the smaller values of the measure (`capDescent_edge_step`,
`capDescent_visit_step`).

## Main definitions

* `PositionDescent.ProcKind`: the kinds of the procedures, as the measure orders them.
* `PositionDescent.procMeasure`: the measure of a call.

## Main results

* `capDescent_edge_step`, `capDescent_visit_step`: the steps of the induction for the edge
  procedure and the visit procedure.
* `PositionDescent.procMeasure_root`: the measure of the procedures below every rank does not
  depend on the root row.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour
open Cslib.Catalytic (VertexCatState)

namespace PositionDescent

variable {ρ σ : Type}

/-- The kinds of the procedures of the descent program, as the measure orders them at one rank:
the tests and phases (`leaf`) and the action of the visits (`act`) below every rank, then the row
procedures, the edge procedure, the visit, the visit of a candidate (`cand`), the comparison of two
candidates (`test`), the representative test (`rep`), the route and the inverse route
(`routeBack`), which may run the route of its group. -/
inductive ProcKind
  | leaf
  | act
  | row
  | edge
  | visit
  | cand
  | test
  | rep
  | route
  | routeBack

variable (D : PositionDescent ρ σ) (root : ρ) (budget : ρ → ℕ) in
/-- The rank of the route at a walk node: that of the group of the walk. -/
def routeRank : Node → ℕ ×ₗ ℕ
  | .walk rs ℓ _ => D.gRank root budget rs ℓ
  | _ => toLex (0, 0)

variable (D : PositionDescent ρ σ) (root : ρ) (budget : ρ → ℕ) in
/-- **The measure of a call** of procedure `p` of the kind `kind p` at the global registers `g`,
by the node `k` that the node register holds: the row procedures and the edge procedure at the
rank of `k`, the visit at the rank of the group whose candidate `k` is, the visits and comparisons
of candidates, the representative test and the route at the rank of the group of the walk `k`,
and the other procedures below every rank. The inverse route works at the rank of `k` too, the
group of its route, above the route; so does the predecessor step of the edge procedure at a node
that runs it (`PositionDescent.routesBack`), above the inverse route. -/
noncomputable def procMeasure (B node : ℕ) (kind : ℕ → ProcKind) (p : ℕ) (g args : List ℕ) :
    (ℕ ×ₗ ℕ) ×ₗ ℕ :=
  match kind p with
  | .leaf => toLex (toLex (0, 0), 0)
  | .act => toLex (toLex (0, 0), 1)
  | .row => toLex (D.eRank root budget (D.heldNode root B node g), 0)
  | .edge => toLex (D.eRank root budget (D.heldNode root B node g),
      if args.getD 0 0 = 1 ∧ routesBack (D.heldNode root B node g) = true then 9 else 2)
  | .visit => toLex (D.gRank root budget (candGroup (D.heldNode root B node g)).1
      (candGroup (D.heldNode root B node g)).2, 3)
  | .cand => toLex (D.routeRank root budget (D.heldNode root B node g), 4)
  | .test => toLex (D.routeRank root budget (D.heldNode root B node g), 5)
  | .rep => toLex (D.routeRank root budget (D.heldNode root B node g), 6)
  | .route => toLex (D.routeRank root budget (D.heldNode root B node g), 7)
  | .routeBack => toLex (D.eRank root budget (D.heldNode root B node g), 8)

/-- The measure of the procedures below every rank does not depend on the root row. -/
theorem procMeasure_root {D : PositionDescent ρ σ} {root root' : ρ} {budget : ρ → ℕ}
    {B node : ℕ} {kind : ℕ → ProcKind} {q : ℕ} (hq : kind q = .leaf ∨ kind q = .act)
    (g args : List ℕ) :
    D.procMeasure root budget B node kind q g args =
      D.procMeasure root' budget B node kind q g args := by
  rcases hq with hq | hq <;> simp only [procMeasure, hq]

/-! ### The specifications at the context of their layout

The specifications of the procedures that depend on the root row hold only at global registers
in the layout of their context `v` (`CtxRb`), so a procedure of the descent can be specified by
`ctxSpec` at the root row that the context register names. The stop test and the action do not
depend on the root row. -/

section CtxGuard

variable {D : PositionDescent ρ ℕ} {root : ρ} {Lb : ℕ → Prop} {Lg cur node ctx v B : ℕ}
  {X : ℕ → Prop} {p : ℕ} {g args : List ℕ}

/-- The edge procedure of the visits is specified only at its context. -/
theorem visEdgeSpec_ctx {u K : ℕ} {nRow nRoute : List Record → ℕ → ℕ}
    (h : (D.visEdgeSpec root Lb Lg cur ctx v X u node B K nRow nRoute).pre p g args) :
    g.getD ctx 0 = v := by
  obtain ⟨-, k, i, z, -, hR, -⟩ := h
  exact hR.1.2.1

/-- The visit procedure is specified only at its context. -/
theorem visitSpec_ctx {vis base Bv n₀ b V sL aB : ℕ} {nr : List Record → ℕ → ℕ}
    {F : ℕ → ℕ → VertexCatState Bv n₀ → VertexCatState Bv n₀ × ℕ}
    (h : (D.visitSpec root Lb B Lg cur node ctx v vis base Bv n₀ b V sL aB F nr).pre p g args) :
    g.getD ctx 0 = v := by
  obtain ⟨t, s, T, z, ye, N, -, -, -, hR, -⟩ := h
  exact hR.1.2.1
end CtxGuard

end PositionDescent


/-! ### The steps of the induction -/

section Capped

open Matrix Cslib.RowCompression NormalizedMoments
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams PositionDescent Cslib.Catalytic

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin : ℕ} {base : Move ℕ} {low : RowCallData concreteParams.m → Move ℕ}
  {M₀ tokens : ℕ} {admits : ℕ → ℕ → Bool} {K : ℕ}

set_option hygiene false in
/-- The descent of the final positions with its starts below `K`, with the parameters of the
section. -/
local notation "𝒟" => (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K :
  PositionDescent (DescentRow P) ℕ)

variable {Q : WithCalls} {w : List Bool} {W G : ℕ} {a : PreIdx} {Lg cur ctx v E u : ℕ}
  {X : ℕ → Prop} {nRow nRoute : List PositionDescent.Record → ℕ → ℕ} {B : ℕ}
  {sel : ℕ → Spec} {kind : ℕ → ProcKind} {root : DescentRow P}

set_option hygiene false in
/-- The measure of the calls of the descent program, with the parameters of the section. -/
local notation "μ" => (𝒟).procMeasure root DescentRow.budget B a.node kind

/-- **The step of the induction for the edge procedure of the visits**: it meets its
specification (`capDescent_visEdge_holdsAt`) if the row procedures, the route, the inverse route
and the start test meet theirs at the smaller values of the measure. The start test is a leaf, the
other row procedures are ranked at the node of the call, the route at the group of its walk, and
the inverse route at the node of the call too, but below the predecessor step there. -/
theorem capDescent_edge_step (hbaseV : base.Valid tokens (· < P))
    (hlowV : ∀ R, (low R).Valid tokens (· < P)) (hN : N ≤ tokens)
    (hadm : ∀ x i, admits x i = true → i < compatibleCapacity concreteParams.K 1 0)
    (hs : (𝒟).RowSel root (· < P) (CtxRb Lg cur a.node ctx v X) B sel a G nRow nRoute)
    (hkE : kind E = .edge) (hkA : kind a.admits = .leaf) (hkR : kind a.route = .route)
    (hkB : kind a.routeBack = .routeBack)
    (hkRow : ∀ q ∈ [a.child, a.up, a.close, a.back, a.popOk, a.unclose], kind q = .row)
    (hnth : PrimComputes Q a.nth Nums.nth) (hdrop : PrimComputes Q a.drop Nums.drop)
    (hcons : PrimComputes Q a.cons Nums.cons) (hpair : PrimComputes Q a.pair Nat.pair)
    (hunpair : PrimComputes Q a.unpair fun n s => if s = 0 then n.unpair.1 else n.unpair.2)
    (hB : 7 ≤ B) (hKB : K ≤ B)
    (hbs : Q.body a.step = stepBody a.toDescentIdx B) (hbp : Q.body a.pre = preBody a B K)
    (hb : Q.body E = edgeBody a.toEdgeIdx B (.mul (.const (2 * B * B)) (.reg 1))
      ((𝒟).pk root B (.done [])))
    (hnode : a.node < Lg) (hcn : a.node ≠ cur) (hrn : a.node ≠ ctx) (hXn : ¬ X a.node)
    (hW : 16 * (2 * szBound (descentDigits p.walk N tokens) root.budget K tokens B + 1) ≤ W)
    (hG : Lg * (2 * (Nat.size P + Nat.size v +
      szBound (descentDigits p.walk N tokens) root.budget K tokens B + u) + 1) ≤ G)
    (g args : List ℕ) (hBel : (Spec.pick sel).Below Q w W G (· < ·) μ (μ E g args)) :
    ((𝒟).visEdgeSpec root (· < P) Lg cur ctx v X u a.node B K nRow
      nRoute).HoldsAt Q w W G E g args := by
  refine capDescent_visEdge_holdsAt hbaseV hlowV hN hadm root hs (fun g' args' =>
    Spec.pick_holdsAt.mp (hBel _ g' args' ?_)) g args (fun z hR hz _ q hq g' args' x hR' => ?_)
    (fun z hR hz hk1 q hq g' args' x hR' => ?_) hnth hdrop hcons hpair hunpair hB hKB hbs hbp hb
    hnode hcn hrn hXn hW hG
  · simp only [procMeasure, hkA, hkE]
    exact Prod.Lex.toLex_strictMono <|
      Prod.mk_lt_mk_of_le_of_lt bot_le (by split_ifs <;> norm_num)
  · have hk : (𝒟).heldNode root B a.node g = z.2 := heldNode_eq hB hR.2
    have hk' : (𝒟).heldNode root B a.node g' = z.2 := heldNode_eq hB hR'.2
    have hrow : ∀ q, kind q = .row → μ q g' args' < μ E g args := fun q hq => by
      simp only [procMeasure, hq, hkE, hk, hk']
      exact Prod.Lex.toLex_strictMono <|
        Prod.mk_lt_mk_of_le_of_lt le_rfl (by split_ifs <;> norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · obtain ⟨y, k⟩ := z
      cases k with
      | walk rs ℓ o =>
        refine Spec.pick_holdsAt.mp (hBel _ g' args' ?_)
        simp only [procMeasure, hkR, hkE, hk, hk', routeRank]
        exact Prod.Lex.toLex_lt_toLex.mpr (.inl (gRank_lt_eRank_walk capDescent_budgeted hz.2))
      | _ =>
        rw [hs.route]
        exact routeSpec_holdsAt_of_not_walk hB hR'.2 (by simp)
    all_goals exact Spec.pick_holdsAt.mp (hBel _ g' args' (hrow _ (hkRow _ (by simp))))
  · have hk : (𝒟).heldNode root B a.node g = z.2 := heldNode_eq hB hR.2
    have hk' : (𝒟).heldNode root B a.node g' = z.2 := heldNode_eq hB hR'.2
    have hrow : ∀ q, kind q = .row → μ q g' args' < μ E g args := fun q hq => by
      simp only [procMeasure, hq, hkE, hk, hk']
      exact Prod.Lex.toLex_strictMono <|
        Prod.mk_lt_mk_of_le_of_lt le_rfl (by split_ifs <;> norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Spec.pick_holdsAt.mp (hBel _ g' args' (hrow _ (hkRow _ (by simp))))
    · cases hr : routesBack z.2
      · rw [hs.routeBack]
        refine routeBackSpec_holdsAt_of_not hB hR'.2 (fun rs ℓ o h => ?_) (fun rs ℓ e h => ?_)
        · rw [h] at hr
          exact Bool.noConfusion hr
        · rw [h] at hr
          exact Bool.noConfusion hr
      · refine Spec.pick_holdsAt.mp (hBel _ g' args' ?_)
        simp only [procMeasure, hkB, hkE, hk, hk', hk1, hr, and_self, ↓reduceIte]
        exact Prod.Lex.toLex_strictMono <| Prod.mk_lt_mk_of_le_of_lt le_rfl (by norm_num)
    all_goals exact Spec.pick_holdsAt.mp (hBel _ g' args' (hrow _ (hkRow _ (by simp))))

variable {St A vis vb b V Bv n₀ sK β : ℕ}

/-- **The step of the induction for the visit procedure**: it meets its specification
(`capDescent_visit_holdsAt`) with the action `F` if the edge procedure and the stop test meet theirs
at the smaller values of the measure, and the action procedure acts by `F` once it meets its own
(`hact`; `phase_act_call` for the phases), all at the group `ℓ` of `rs` of the node of `g` (`hg`).
The edge procedure is called at the nodes below that group, which have at most its rank. -/
theorem capDescent_visit_step (hbaseV : base.Valid tokens (· < P))
    (hlowV : ∀ R, (low R).Valid tokens (· < P)) (hN : N ≤ tokens)
    (hadm : ∀ x i, admits x i = true → i < compatibleCapacity concreteParams.K 1 0)
    {nr : List Record → ℕ → ℕ} {sL sV vp Xn : ℕ} {rs : List Record} {ℓ : ℕ}
    (hselE : sel E = (𝒟).visEdgeSpec root (· < P) Lg cur ctx v (visKept vis vb) sK a.node B
      K nRow nRoute)
    (hselSt : sel St = (𝒟).stopSpec root a.node B sK G)
    {F : ℕ → ℕ → VertexCatState Bv n₀ → VertexCatState Bv n₀ × ℕ} {aB : ℕ}
    (hact : (∀ g args, (sel A).HoldsAt Q w W G A g args) → ∀ t, t < aB → ∀ {s θ g z},
      visR (𝒟) root B Lg cur a.node ctx v vis vb Bv n₀ s θ g z →
      (𝒟).Legal root (· < P) z → Below rs ℓ z.2 → s < V → stopAt rs.length z.2 = true →
      (Spec.pick sel).Call Q w W G A g [t, 0] (nr rs ℓ) fun g' r =>
        visR (𝒟) root B Lg cur a.node ctx v vis vb Bv n₀ s (F t z.1 θ).1 g' z ∧
          r = (F t z.1 θ).2)
    (hF : ∀ t, t < aB → ∀ T y, (𝒟).Legal root (· < P) y → Below rs ℓ y.2 →
      stopAt rs.length y.2 = true → (F t y.1 T).2 + 1 < 2 ^ sL) (haB : aB ≤ 2 ^ sL)
    (hkE : kind E = .edge) (hkSt : kind St = .leaf) (hkA : kind A = .act)
    (hkV : kind vp = .visit)
    (hRow : ∀ {rs' r ℓ'}, (𝒟).row root rs' = some r → ℓ' ≤ (𝒟).groups r →
      rs' = rs ∧ ℓ ≤ ℓ' ∨ Ext rs ℓ rs' → nRow rs' ℓ' + β * r.slack ℓ' ≤ Xn)
    (hRoute : ∀ {rs' r ℓ'}, (𝒟).row root rs' = some r → ℓ' < (𝒟).groups r →
      rs' = rs ∧ ℓ < ℓ' ∨ Ext rs ℓ rs' → nRoute rs' ℓ' + β * r.slack ℓ' ≤ Xn)
    (hβ : 128 * descentDigits p.walk N tokens ≤ β) (hB : 7 ≤ B) (hb : 6 ≤ b)
    (hK : vertexCatBits Bv n₀ < sK) (hPK : P ≤ 2 ^ sK) (hvK : v < 2 ^ sK) (hVK : V ≤ 2 ^ sK)
    (hpkb : ∀ {k}, (𝒟).NodeLegal root k → (𝒟).pk root B k < 2 ^ sK)
    (hGK : Lg * (2 * sK + 1) ≤ G) (hvL : vis < Lg) (hvc : vis ≠ cur) (hvr : vis ≠ ctx)
    (hvn : vis ≠ a.node)
    (hn : width [B + K + 8, B + K + 8] + 1 + (Xn + 64 * descentDigits p.walk N tokens +
      32 * Nat.size (𝒟).tokens + 273) ≤ nr rs ℓ)
    (hsLK : sL ≤ sK) (hW : 8 * (2 * sV + 1) ≤ W) (hsV : sL ≤ sV)
    (hVs : V ≤ 2 ^ sV) (hbL : b < 2 ^ sL) (hvp : Q.body vp = visitBody E St A vis b)
    (g args : List ℕ) (hg : candGroup ((𝒟).heldNode root B a.node g) = (rs, ℓ))
    (hBel : (Spec.pick sel).Below Q w W G (· < ·) μ (μ vp g args)) :
    ((𝒟).visitSpec root (· < P) B Lg cur a.node ctx v vis vb Bv n₀ b V sL aB F nr).HoldsAt
      Q w W G vp g args := by
  have hlow : ∀ {q}, kind q = .leaf ∨ kind q = .act → ∀ g' args',
      (sel q).HoldsAt Q w W G q g' args' := by
    rintro q hq g' args'
    refine Spec.pick_holdsAt.mp (hBel _ g' args' ?_)
    rcases hq with hq | hq <;>
    · simp only [procMeasure, hq, hkV]
      exact Prod.Lex.toLex_strictMono <| Prod.mk_lt_mk_of_le_of_lt bot_le (by norm_num)
  refine capDescent_visit_holdsAt hbaseV hlowV hN hadm hselE g hg
    (fun g' args' z hR hz hbz he => ?_)
    hselSt (hlow (.inl hkSt)) (hact (hlow (.inr hkA))) hF haB hRow hRoute hβ hB hb hK hPK hvK
    hVK hpkb hGK hvL hvc hvr hvn hn hsLK hW hsV hVs hbL hvp args
  refine Spec.pick_holdsAt.mp (hBel _ g' args' ?_)
  simp only [procMeasure, hkE, hkV, heldNode_eq hB hR.2, hg]
  split_ifs with h
  · exact Prod.Lex.toLex_lt_toLex.mpr
      (.inl (eRank_lt_of_below capDescent_budgeted hz.2 hbz (he h.1) h.2))
  · exact Prod.Lex.toLex_strictMono <| Prod.mk_lt_mk_of_le_of_lt
      (eRank_le_of_below capDescent_budgeted hz.2 hbz) (by norm_num)

end Capped

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
