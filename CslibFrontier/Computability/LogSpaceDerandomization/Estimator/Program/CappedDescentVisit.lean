/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedDescentVisitSpec
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentRowSpec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsTourVisit

/-!
# The edge and visit procedures of the capped descent

This file proves the specifications of `CappedDescentVisitSpec.lean` for the capped descent.
The step is asked of the edge procedure at every node of the region, the predecessor step only at
the targets of a step, which are never entry nodes of the visit
(`PositionDescent.not_entry_of_below_step`): the predecessor step at an entry node would run the
inverse route of the group of the visit itself.

## Main results

* `capDescent_visEdge_holdsAt`: the edge procedure of the capped descent meets it.
* `capDescent_visit_holdsAt`: the visit procedure meets `visitSpec` for any action procedure
  that acts by `F`; `phase_act_call`: the phases do.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour

section Capped

open Matrix Cslib.RowCompression NormalizedMoments
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams PositionDescent

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin : ℕ} {base : Move ℕ} {low : RowCallData concreteParams.m → Move ℕ}
  {M₀ tokens : ℕ} {admits : ℕ → ℕ → Bool} {K : ℕ}

set_option hygiene false in
/-- The descent of the final positions with its starts below `K`, with the parameters of the
section. -/
local notation "𝒟" => (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K :
  PositionDescent (DescentRow P) ℕ)

variable {S : Spec} {Q : WithCalls} {w : List Bool} {W G : ℕ} {a : PreIdx} {Lg cur ctx v E u : ℕ}
  {X : ℕ → Prop} {nRow nRoute : List PositionDescent.Record → ℕ → ℕ} {B : ℕ}

/-- **The edge procedure of the visits of the capped descent** meets its specification
`PositionDescent.visEdgeSpec` in the layout `CtxRb` with any kept values below `2 ^ u`, if the
row procedures are specified under `sel` (`PositionDescent.RowSel`) and meet their
specifications at the node of the state of the call (`hA`; `hHs` those of the step for `k ≠ 1`,
`hHp` those of the predecessor step for `k = 1`), with the primitives, bodies and widths of
`capDescent_edgeHyp`. -/
theorem capDescent_visEdge_holdsAt (hbaseV : base.Valid tokens (· < P))
    (hlowV : ∀ R, (low R).Valid tokens (· < P)) (hN : N ≤ tokens)
    (hadm : ∀ x i, admits x i = true → i < compatibleCapacity concreteParams.K 1 0)
    (root : DescentRow P) {sel : ℕ → Spec}
    (hs : (𝒟).RowSel root (· < P) (CtxRb Lg cur a.node ctx v X) B sel a G nRow nRoute)
    (hA : ∀ g args, (sel a.admits).HoldsAt Q w W G a.admits g args) (g : List ℕ)
    (args : List ℕ)
    (hHs : ∀ z, EdgeR (CtxRb Lg cur a.node ctx v X (g.getD · 0)) a.node ((𝒟).pk root B) g z →
      (𝒟).Legal root (· < P) z → args.getD 0 0 ≠ 1 → ∀ q ∈ [a.route, a.child, a.up, a.close],
        ∀ g' args' x, EdgeR (CtxRb Lg cur a.node ctx v X (g.getD · 0)) a.node ((𝒟).pk root B) g'
          (x, z.2) → (sel q).HoldsAt Q w W G q g' args')
    (hHp : ∀ z, EdgeR (CtxRb Lg cur a.node ctx v X (g.getD · 0)) a.node ((𝒟).pk root B) g z →
      (𝒟).Legal root (· < P) z → args.getD 0 0 = 1 →
      ∀ q ∈ [a.back, a.routeBack, a.popOk, a.unclose],
        ∀ g' args' x, EdgeR (CtxRb Lg cur a.node ctx v X (g.getD · 0)) a.node ((𝒟).pk root B) g'
          (x, z.2) → (sel q).HoldsAt Q w W G q g' args')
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
      szBound (descentDigits p.walk N tokens) root.budget K tokens B + u) + 1) ≤ G) :
    ((𝒟).visEdgeSpec root (· < P) Lg cur ctx v X u a.node B K nRow nRoute).HoldsAt Q w W G E g
      args := by
  intro hpre
  obtain ⟨hX, k, i, z, rfl, hR, hz, hk, hi1, hi⟩ := hpre
  have H := capDescent_edgeHyp (Ls := fun z' => z' = z ∧ k ≠ 1) (Lp := fun z' => z' = z ∧ k = 1)
    (Lc := fun _ => False) (nS := (𝒟).nodeNeed nRow nRoute z.2 k) hbaseV hlowV hN hadm root
    (fun h => h.1 ▸ hz) (fun h => h.1 ▸ hz) False.elim False.elim
    (fun h => h.1 ▸ rowHyp_of_holdsAt hB hs CtxRb.getD_self CtxRb.of_self hA fun q hq =>
      hHs z hR hz h.2 q hq)
    (fun h => h.1 ▸ preRowHyp_of_holdsAt hB hs CtxRb.getD_self CtxRb.of_self hA fun q hq =>
      hHp z hR hz h.2 q hq)
    (fun h => h.1 ▸ step_le_nodeNeed nRow nRoute _ h.2)
    (fun h hi' => by
      obtain ⟨rfl, hk1⟩ := h
      rw [hk1]
      exact pre_le_nodeNeed nRow nRoute hi')
    hnth hdrop hcons hpair hunpair hB hKB hbs hbp hb hnode hcn hrn hXn hX hW hG
  rw [visEdgeSpec_need hB hR.2]
  refine H.holds [k, i] (.inl ⟨z, hR⟩) ⟨k, i, rfl, .inl ⟨z, hR, fun h => ⟨rfl, by omega⟩,
    fun h => ⟨rfl, h⟩, ?_, hk, hi1, hi⟩⟩
  by_cases h : k = 1
  exacts [.inr ⟨rfl, h⟩, .inl ⟨rfl, h⟩]

/-! ### The hypotheses of a visit of the capped descent -/

section Visit

open Cslib.Catalytic

variable {sel : ℕ → Spec} {vb : ℕ} {St A vis b V Bv n₀ sK β Xn n : ℕ}
  {rs : List Record} {ℓ : ℕ} {root : DescentRow P}

/-- **A call of the edge procedure in a visit**: under `Spec.pick sel` with the edge procedure
specified by `visEdgeSpec`, at a legal state below the group `ℓ` of `rs` in the layout of a visit,
the call on `[k, i]` fits the budget `n` of the visit (`below_nodeNeed`) and gives the
postcondition of the edge procedure in the layout with the kept values of the registers. -/
private theorem visEdge_call
    (hselE : sel E = (𝒟).visEdgeSpec root (· < P) Lg cur ctx v (visKept vis vb) sK a.node B K
      nRow nRoute)
    (hE : ∀ g args z, EdgeR (CtxRb Lg cur a.node ctx v (visKept vis vb) (g.getD · 0)) a.node
      ((𝒟).pk root B) g z → (𝒟).Legal root (· < P) z → Below rs ℓ z.2 →
        (args.getD 0 0 = 1 → ¬ Entry rs ℓ z.2) → (sel E).HoldsAt Q w W G E g args)
    (hRow : ∀ {rs' r ℓ'}, (𝒟).row root rs' = some r → ℓ' ≤ (𝒟).groups r →
      rs' = rs ∧ ℓ ≤ ℓ' ∨ Ext rs ℓ rs' → nRow rs' ℓ' + β * r.slack ℓ' ≤ Xn)
    (hRoute : ∀ {rs' r ℓ'}, (𝒟).row root rs' = some r → ℓ' < (𝒟).groups r →
      rs' = rs ∧ ℓ < ℓ' ∨ Ext rs ℓ rs' → nRoute rs' ℓ' + β * r.slack ℓ' ≤ Xn)
    (hβ : 128 * descentDigits p.walk N tokens ≤ β) (hB : 7 ≤ B)
    (hK : vertexCatBits Bv n₀ < sK) (hVK : V ≤ 2 ^ sK)
    (hn : width [B + K + 8, B + K + 8] + 1 + (Xn + 64 * descentDigits p.walk N tokens +
      32 * Nat.size (𝒟).tokens + 273) ≤ n)
    {s : ℕ} {θ : VertexCatState Bv n₀} {g : List ℕ} {z : ℕ × Node}
    (hR : visR (𝒟) root B Lg cur a.node ctx v vis vb Bv n₀ s θ g z)
    (hz : (𝒟).Legal root (· < P) z) (hb : Below rs ℓ z.2) (hs : s < V) {k i : ℕ}
    (he : k = 1 → ¬ Entry rs ℓ z.2) (hk : k ≤ 5 ∨ k = 8) (hi1 : k = 1 → i < nc z.2)
    (hi : i ≤ nc z.2) :
    (Spec.pick sel).Call Q w W G E g [k, i] n (EdgeOK ((𝒟).tour root)
      (EdgeR (CtxRb Lg cur a.node ctx v (visKept vis vb) (g.getD · 0)) a.node
        ((𝒟).pk root B))
      (EdgeRb (CtxRb Lg cur a.node ctx v (visKept vis vb) (g.getD · 0)) a.node) .start
      (.done []) port k i g) := by
  rw [Spec.pick_call]
  have hE' := hE g [k, i] z (visR_kept hR) hz hb he
  rw [hselE] at hE' ⊢
  refine ⟨hE', ⟨fun j hj => ?_, k, i, z, rfl, visR_kept hR, hz, hk, hi1, hi⟩, ?_,
    fun g' v h => h⟩
  · rw [hR.1.2.2 j hj]
    exact visVals_lt hK (hs.trans_le hVK) j
  · rw [visEdgeSpec_need hB hR.2]
    have := below_nodeNeed hRow hRoute capDescent_budgeted (fun r => (DescentRow.slack_zero r).le)
      (fun r ℓ => DescentRow.slack_le_succ r ℓ) (fun r ℓ => DescentRow.slack_succ_le r ℓ) hβ hz.2 hb
      he
    simp only [List.getD_cons_zero]
    omega

/-- **The hypotheses of a visit of the capped descent** from a candidate of the group `ℓ` of the row
of the records `rs`, under the specification `Spec.pick sel` of the program `Q` whose edge procedure
and stop test meet `visEdgeSpec` and `stopSpec`, and whose action procedure `A` acts on `[t, 0]` by
`F t` at the vertex of a legal state below the group that the stop test accepts (`hact`;
`phase_act_call` for a phase). The legal states are those
of the tour below the group (`PositionDescent.Below`), so the budget `n` of the calls covers the row
procedures from the group `ℓ` on and of the rows opened there (`hRow`, `hRoute`), as
`below_nodeNeed` bounds them. The registers hold the cursor, the packed node, the context, the stack
of the visits in register `vis` and the registers of the vertex test from `vb` on, all below `2
^ sK`. -/
private theorem capDescent_visitHyp (hbaseV : base.Valid tokens (· < P))
    (hlowV : ∀ R, (low R).Valid tokens (· < P)) (hN : N ≤ tokens)
    (hadm : ∀ x i, admits x i = true → i < compatibleCapacity concreteParams.K 1 0)
    (hselE : sel E = (𝒟).visEdgeSpec root (· < P) Lg cur ctx v (visKept vis vb) sK a.node B K
      nRow nRoute)
    (hE : ∀ g args z, EdgeR (CtxRb Lg cur a.node ctx v (visKept vis vb) (g.getD · 0)) a.node
      ((𝒟).pk root B) g z → (𝒟).Legal root (· < P) z → Below rs ℓ z.2 →
        (args.getD 0 0 = 1 → ¬ Entry rs ℓ z.2) → (sel E).HoldsAt Q w W G E g args)
    (hselSt : sel St = (𝒟).stopSpec root a.node B sK G)
    (hSt : ∀ g args, (sel St).HoldsAt Q w W G St g args)
    {F : ℕ → ℕ → VertexCatState Bv n₀ → VertexCatState Bv n₀ × ℕ} (t : ℕ)
    (hact : ∀ {s θ g z}, visR (𝒟) root B Lg cur a.node ctx v vis vb Bv n₀ s θ g z →
      (𝒟).Legal root (· < P) z → Below rs ℓ z.2 → s < V → stopAt rs.length z.2 = true →
      (Spec.pick sel).Call Q w W G A g [t, 0] n
        fun g' r => visR (𝒟) root B Lg cur a.node ctx v vis vb Bv n₀ s (F t z.1 θ).1 g' z ∧
          r = (F t z.1 θ).2)
    (hRow : ∀ {rs' r ℓ'}, (𝒟).row root rs' = some r → ℓ' ≤ (𝒟).groups r →
      rs' = rs ∧ ℓ ≤ ℓ' ∨ Ext rs ℓ rs' → nRow rs' ℓ' + β * r.slack ℓ' ≤ Xn)
    (hRoute : ∀ {rs' r ℓ'}, (𝒟).row root rs' = some r → ℓ' < (𝒟).groups r →
      rs' = rs ∧ ℓ < ℓ' ∨ Ext rs ℓ rs' → nRoute rs' ℓ' + β * r.slack ℓ' ≤ Xn)
    (hβ : 128 * descentDigits p.walk N tokens ≤ β) (hB : 7 ≤ B) (hb : 6 ≤ b)
    (hK : vertexCatBits Bv n₀ < sK) (hPK : P ≤ 2 ^ sK) (hvK : v < 2 ^ sK) (hVK : V ≤ 2 ^ sK)
    (hm : rs.length < 2 ^ sK) (hpkb : ∀ {k}, (𝒟).NodeLegal root k → (𝒟).pk root B k < 2 ^ sK)
    (hGK : Lg * (2 * sK + 1) ≤ G) (hvL : vis < Lg) (hvc : vis ≠ cur) (hvr : vis ≠ ctx)
    (hvn : vis ≠ a.node)
    (hn : width [B + K + 8, B + K + 8] + 1 + (Xn + 64 * descentDigits p.walk N tokens +
      32 * Nat.size (𝒟).tokens + 273) ≤ n) :
    VisitHyp (Spec.pick sel) Q w W G ((𝒟).tour root)
      (fun z => (𝒟).Legal root (· < P) z ∧ Below rs ℓ z.2)
      (fun s T g z => visR (𝒟) root B Lg cur a.node ctx v vis vb Bv n₀ s T g z)
      E St A vis b V n rs.length t 0 (fun z => stopAt rs.length z.2)
      (fun T z => (F t z.1 T).1) (fun T z => (F t z.1 T).2) := by
  have hsd : ((𝒟).tour root).Sound ((𝒟).Legal root (· < P)) :=
    sound (capDescent_valid hbaseV hlowV hN hadm root)
  have hsm : ∀ {s θ g z}, visR (𝒟) root B Lg cur a.node ctx v vis vb Bv n₀ s θ g z →
      (𝒟).Legal root (· < P) z → s < V → Small Lg sK g := fun hR hz hs =>
    capLayout_small hR (hz.1.trans_le hPK) (hpkb hz.2) hvK fun j _ =>
      visVals_lt hK (hs.trans_le hVK) j
  refine ⟨fun hx hs h => ⟨hsd.step_legal hx.1 h, below_step hx.2 hs h⟩,
    fun hx _ h => (hsd.pre_eq hx.1 h).2, by omega, fun {z} _ _ => ?_, fun h => ?_,
    fun s' h => visR_write h hvL hvc hvr hvn s', fun h hz hs => (hsm h hz.1 hs).width_le.trans hGK,
    fun {s θ g z} hR hz hst hs => ?_, fun {s θ g x y} hR hx hst hxy hs => ?_,
    fun {s θ g z} hR hz hst hs => ?_, fun {s θ g z} hR hz hs => ?_,
    fun {s θ g z} hR hz hs hst => hact hR hz.1 hz.2 hs hst⟩
  · have : PositionDescent.idx z.2 ≤ 4 := by
      cases z.2 with
      | pop _ ℓ' n' =>
        simp only [PositionDescent.idx]
        split_ifs <;> omega
      | _ => simp [PositionDescent.idx]
    change PositionDescent.idx z.2 + 1 < b
    omega
  · rw [h.1.2.2 _ (.inl rfl)]
    simp [visVals]
  · refine (visEdge_call hselE hE hRow hRoute hβ hB hK hVK hn hR hz.1 hz.2 hs (by omega)
      (.inl (by omega)) (by omega) (Nat.zero_le _)).imp fun g' v h =>
        elim_of_kept hR (h z (visR_kept hR))
  · have hy : (𝒟).Legal root (· < P) y := hsd.step_legal hx.1 hxy
    have hi := (hsd.pre_eq hx.1 hxy).1
    refine (visEdge_call hselE hE hRow hRoute hβ hB hK hVK hn hR hy (below_step hx.2 hst hxy) hs
      (fun _ => not_entry_of_below_step hx.2 hxy) (.inl (by omega)) (fun _ => hi) hi.le).imp
        fun g' v h => elim_of_kept hR (h y (visR_kept hR))
  · exact (visEdge_call hselE hE hRow hRoute hβ hB hK hVK hn hR hz.1 hz.2 hs (by omega)
      (.inl (by omega)) (by omega) (Nat.zero_le _)).imp fun g' v h => h z (visR_kept hR)
  · rw [Spec.pick_call]
    rw [hselSt] at hSt ⊢
    exact ⟨hSt g _, ⟨(hsm hR hz.1 hs).width_le.trans hGK, rs.length, z.2, rfl, hm, hR.2,
      hpkb hz.1.2⟩, Nat.zero_le _, fun g' v ⟨h1, h2⟩ => ⟨h1, h2 z.2 hR.2⟩⟩

/-- **The visit procedure of the capped descent meets its specification** (`visitSpec`) at
registers `g` whose node has the group `ℓ` of the row of `rs` (`hg`): the premises are asked for
that group only, the action and its value bound at the legal states below it that the stop test
accepts. `capDescent_visitHyp` holds for the region below the group with the call budget
`nr rs ℓ`, and `Turing.CounterProgram.WithCalls.Tour.visit_triple` runs the visit; the
postconditions for the catalytic states of the layout agree, since runs are deterministic. -/
theorem capDescent_visit_holdsAt (hbaseV : base.Valid tokens (· < P))
    (hlowV : ∀ R, (low R).Valid tokens (· < P)) (hN : N ≤ tokens)
    (hadm : ∀ x i, admits x i = true → i < compatibleCapacity concreteParams.K 1 0)
    {nr : List Record → ℕ → ℕ} {sL sV vp : ℕ}
    (hselE : sel E = (𝒟).visEdgeSpec root (· < P) Lg cur ctx v (visKept vis vb) sK a.node B K
      nRow nRoute)
    (g : List ℕ) (hg : candGroup ((𝒟).heldNode root B a.node g) = (rs, ℓ))
    (hE : ∀ g' args z, EdgeR (CtxRb Lg cur a.node ctx v (visKept vis vb) (g'.getD · 0)) a.node
      ((𝒟).pk root B) g' z → (𝒟).Legal root (· < P) z → Below rs ℓ z.2 →
        (args.getD 0 0 = 1 → ¬ Entry rs ℓ z.2) → (sel E).HoldsAt Q w W G E g' args)
    (hselSt : sel St = (𝒟).stopSpec root a.node B sK G)
    (hSt : ∀ g args, (sel St).HoldsAt Q w W G St g args)
    {F : ℕ → ℕ → VertexCatState Bv n₀ → VertexCatState Bv n₀ × ℕ} {aB : ℕ}
    (hact : ∀ t, t < aB → ∀ {s θ g z},
      visR (𝒟) root B Lg cur a.node ctx v vis vb Bv n₀ s θ g z →
      (𝒟).Legal root (· < P) z → Below rs ℓ z.2 → s < V → stopAt rs.length z.2 = true →
      (Spec.pick sel).Call Q w W G A g [t, 0] (nr rs ℓ) fun g' r =>
        visR (𝒟) root B Lg cur a.node ctx v vis vb Bv n₀ s (F t z.1 θ).1 g' z ∧
          r = (F t z.1 θ).2)
    (hF : ∀ t, t < aB → ∀ T y, (𝒟).Legal root (· < P) y → Below rs ℓ y.2 →
      stopAt rs.length y.2 = true → (F t y.1 T).2 + 1 < 2 ^ sL) (haB : aB ≤ 2 ^ sL)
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
    (args : List ℕ) :
    ((𝒟).visitSpec root (· < P) B Lg cur a.node ctx v vis vb Bv n₀ b V sL aB F nr).HoldsAt
      Q w W G vp g args := by
  intro hpre
  obtain ⟨t, s, T, z₀, ye, M, rfl, hmL, htL, hR, hz, hbz, hM, he, hV⟩ := hpre
  have hg' : candGroup z₀.2 = (rs, ℓ) := heldNode_eq hB hR.2 ▸ hg
  simp only [hg'] at hmL hbz he ⊢
  have H := capDescent_visitHyp hbaseV hlowV hN hadm hselE hE hselSt hSt t (hact t htL) hRow
    hRoute hβ hB hb hK hPK hvK hVK (hmL.trans_le (Nat.pow_le_pow_right (by norm_num) hsLK)) hpkb
    hGK hvL hvc hvr hvn hn
  have key : ∀ T', visR (𝒟) root B Lg cur a.node ctx v vis vb Bv n₀ s T' g z₀ →
      Q.Triple w W G (8 * (2 * sL + 1) + 1 + nr rs ℓ) (· = (g, [rs.length, t, 0]))
        (visitBody E St A vis b) _ :=
    fun T' hR' => visit_triple H hW hsV hVs hbL le_rfl hmL (htL.trans_le haB)
      (Nat.two_pow_pos _) (fun y hy hst => hF t htL T' y hy.1 hy.2 hst) hR' ⟨hz, hbz⟩ hM he hV
  rw [visitSpec_need hB hR.2, hg', hvp]
  refine Triple.forall_post s fun s' => Triple.forall_post T fun T' =>
    Triple.forall_post z₀ fun z' => ?_
  by_cases hR' : visR (𝒟) root B Lg cur a.node ctx v vis vb Bv n₀ s' T' g z'
  · obtain rfl : z' = z₀ := EdgeR.unique (fun h h' => h.1.unique h'.1) (pk_injective hB)
      (visR_kept hR') (visR_kept hR)
    obtain rfl : s' = s := by rw [← H.vis_eq hR', ← H.vis_eq hR]
    exact (key _ hR').conseq (fun _ h => h) fun x hx _ => hx
  · exact (key T hR).conseq (fun _ h => h) fun x _ h => absurd h hR'

end Visit

end Capped

section PhaseAct

open Cslib.Catalytic PositionDescent

/-- **The action of a visit by a phase**: under `Spec.pick sel` whose action procedure `A` meets
`actSpec`, a call on `[ph, 0]` in the layout of a visit whose cursor, packed node and stack fit
`sK` bits acts by `phaseAct` at the vertex of the state, as `capDescent_visit_holdsAt` asks of its
action. -/
theorem phase_act_call {ρ : Type} {D : PositionDescent ρ ℕ} {root : ρ}
    {sel : ℕ → Spec} {Q : WithCalls} {w : List Bool} {W G A B Lg cur node ctx v vis n : ℕ}
    {ix : VertexEqIndex} {Bv n₀ sK : ℕ} (hselA : sel A = actSpec ix Bv n₀ sK G cur)
    (hA : ∀ g args, (sel A).HoldsAt Q w W G A g args) (ph : Fin 64)
    (hnA : 2 * (2 * sK + 1) + 1 + (width [ph.val, 0, 1, 0] + 1) ≤ n)
    (hK : vertexCatBits Bv n₀ < sK) (hvK : v < 2 ^ sK) (hGK : Lg * (2 * sK + 1) ≤ G)
    (hL : ix.base + 12 ≤ Lg)
    (hvis : vis < ix.base ∨ ix.base + 12 ≤ vis) (hc : cur < ix.base ∨ ix.base + 12 ≤ cur)
    (hr : ctx < ix.base ∨ ix.base + 12 ≤ ctx) (hn : node < ix.base ∨ ix.base + 12 ≤ node)
    {s : ℕ} {θ : VertexCatState Bv n₀} {g : List ℕ} {z : ℕ × Node}
    (hR : visR D root B Lg cur node ctx v vis ix.base Bv n₀ s θ g z) (hx : z.1 < 2 ^ sK)
    (hk : D.pk root B z.2 < 2 ^ sK) (hs : s < 2 ^ sK) :
    (Spec.pick sel).Call Q w W G A g [ph.val, 0] n fun g' r =>
      visR D root B Lg cur node ctx v vis ix.base Bv n₀ s (phaseAct Bv n₀ ph.val z.1 θ).1 g'
        z ∧ r = (phaseAct Bv n₀ ph.val z.1 θ).2 := by
  obtain ⟨hl, hg, hT⟩ := visR_block hR hL hvis hc hr hn
  have hcur : g.getD cur 0 = z.1 := hR.1.1.2.1
  have hsm : Small Lg sK g := capLayout_small hR hx hk hvK fun j _ => visVals_lt hK hs j
  rw [Spec.pick_call]
  rw [hselA] at hA ⊢
  refine ⟨hA g _, ⟨⟨ph, rfl⟩, ⟨ph, g.getD cur 0, rfl, hcur ▸ hx⟩,
    hsm.2, by rw [hR.1.1.1]; exact hGK, θ, _, _, hl, hg⟩, hnA, fun g' r hq => ?_⟩
  obtain ⟨rfl, rfl⟩ := hq ph θ _ _ rfl hl hg
  simp only [List.getD_cons_succ, List.getD_cons_zero, hcur, phaseAct_val]
  exact ⟨hT _, trivial⟩

end PhaseAct

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
