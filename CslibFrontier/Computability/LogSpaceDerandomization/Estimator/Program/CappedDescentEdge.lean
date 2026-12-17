/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentEdge
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# The edge procedure of the capped descent

The edge procedure of the descent tour (`PositionDescent.descent_edgeHyp`) has hypotheses on the
layout of the global registers, on the widths of the registers and on the procedures it calls.
For the descent of the final positions with its starts below `K` (`capDescent`) this file
discharges all of them except the row procedures (`PositionDescent.RowHyp`,
`PositionDescent.PreRowHyp`), their budget, the primitives and the bodies at their numbers:

* the layout: the global registers have a fixed length, hold the cursor in one register, the
  packed node in another, and `0` in every other register (`capZ`), so that the cursor and the
  state are unique;
* the widths: the digits of the local registers of the step and predecessor procedures at a legal
  node are linear in the budget of the root row (`PositionDescent.szPre_le`), since the bounds of
  the rows are paid by the slacks (`PositionDescent.Budgeted`), and the slacks and the group counts
  of `capDescent` by the budgets;
* the radix `B = max 7 (K + 1)` of the packing, above the ports of the legal starts;
* the step and predecessor procedures have different numbers, since their bodies differ.

## Main definitions

* `capZ`: the scratch registers of the layout: all but the cursor and the node.
* `PositionDescent.szBound`: the bound on the digits of the local registers.

## Main results

* `PositionDescent.bnd_lt`, `PositionDescent.szPre_le`: the bounds and digits of a legal node by
  the budget of the root row.
* `capDescent_edgeHyp`: the edge procedure of the capped descent meets `EdgeHyp`.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour

namespace PositionDescent

variable {ρ σ : Type} {D : PositionDescent ρ σ} {root : ρ} {budget : ρ → ℕ}
  {slack : ρ → ℕ → ℕ} {α : ℕ}

/-- A bound on the binary digits of the local registers of the step and predecessor procedures,
linear in the budget `M` of the root row. -/
noncomputable def szBound (α M ports tokens B : ℕ) : ℕ :=
  40 * (α * (M + 1)) + 81 * (M + 1) + 40 * Nat.size ports + 16 * Nat.size tokens +
    31 * Nums.len B + 300

private theorem le_two_pow_of_size {n m : ℕ} (h : ∀ o < n, Nat.size o ≤ m) : n ≤ 2 ^ m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · have := Nat.size_le.mp (h (n - 1) (by omega))
    omega

section Bounds

variable (hBud : D.Budgeted budget slack α) (hα : 1 ≤ α)
  (hrep : ∀ c ℓ, ∃ ℓ', ℓ' < D.groups c ∧ D.ordinals c ℓ = D.ordinals c ℓ' ∧
    D.terms c ℓ = D.terms c ℓ')
  (hsl : ∀ c ℓ, slack c ℓ ≤ budget c + 1) (hgr : ∀ c, D.groups c ≤ budget c + 1)

include hBud hα hrep hsl hgr in
/-- The bounds of a row of budget at most `M` are at most `2 ^ (α (M + 1))`. -/
theorem row_vals_le {c : ρ} {M : ℕ} (hc : budget c ≤ M) (ℓ : ℕ) :
    D.ordinals c ℓ ≤ 2 ^ (α * (M + 1)) ∧ D.terms c ℓ ≤ 2 ^ (α * (M + 1)) ∧
      D.groups c ≤ 2 ^ (α * (M + 1)) := by
  obtain ⟨ℓ', hℓ', ho, ht⟩ := hrep c ℓ
  have hs : α * slack c ℓ' ≤ α * (M + 1) := Nat.mul_le_mul_left α ((hsl c ℓ').trans (by omega))
  refine ⟨ho ▸ le_two_pow_of_size fun o hlt => ?_, ht ▸ le_two_pow_of_size fun e hlt => ?_, ?_⟩
  · have := hBud.walk_le hℓ' hlt
    omega
  · have := hBud.term_le hℓ' hlt
    omega
  · have h1 : M + 1 ≤ α * (M + 1) := Nat.le_mul_of_pos_left _ hα
    have h2 := Nat.lt_two_pow_self (n := α * (M + 1))
    have := hgr c
    omega

include hBud hα hrep hsl hgr in
/-- **The bounds of a node** are below `2 ^ (size tokens + size ports + α (M + 1) + 4)` for the
budget `M` of the root row. -/
theorem bnd_lt (k : Node) : D.bnd root k <
    2 ^ (Nat.size D.tokens + Nat.size D.ports + α * (budget root + 1) + 4) := by
  obtain ⟨a, ha⟩ : ∃ a, a = α * (budget root + 1) := ⟨_, rfl⟩
  rw [← ha]
  have hrowB : ∀ rs ℓ, D.bndAt root rs ℓ ≤ 6 * 2 ^ a := by
    intro rs ℓ
    unfold bndAt
    rcases hc : D.row root rs with _ | c
    · simp
    · have hM : budget c ≤ budget root := by
        have := length_add_budget_le (root := root) hBud hc
        omega
      have h0 := row_vals_le hBud hα hrep hsl hgr hM ℓ
      rw [← ha] at h0
      have h1 := row_vals_le hBud hα hrep hsl hgr hM (ℓ - 1)
      have h2 := row_vals_le hBud hα hrep hsl hgr hM (ℓ + 1)
      rw [← ha] at h1 h2
      simp only [Option.elim, rowBnd]
      omega
  have hchild : ∀ rs ℓ e, D.childBnd root rs ℓ e ≤ 2 ^ a := by
    intro rs ℓ e
    unfold childBnd
    rcases hl : D.lineAt root rs ℓ e with _ | l
    · simp
    · rcases hq : l.child with _ | ⟨c', q⟩
      · simp [hq]
      · obtain ⟨c, hc, hl'⟩ := lineAt_eq_some.mp hl
        have h1 := length_add_budget_le (root := root) hBud hc
        have h2 := hBud.child_le hl' hq
        have := (row_vals_le hBud hα hrep hsl hgr (c := c') (M := budget root) (by omega) 0).1
        rw [← ha] at this
        simpa [hq] using this
  have hb : D.bnd root k ≤ D.tokens + D.ports + 7 * 2 ^ a := by
    cases k with
    | start i => simp only [bnd]; omega
    | walk rs ℓ o => have := hrowB rs ℓ; simp only [bnd]; omega
    | chosen rs ℓ e => have := hrowB rs ℓ; have := hchild rs ℓ e; simp only [bnd]; omega
    | arrived rs r => have := hrowB rs r.code; simp only [bnd]; omega
    | done rs =>
      cases rs with
      | nil => simp only [bnd]; omega
      | cons r rs => have := hrowB rs r.code; simp only [bnd]; omega
    | pop rs ℓ n => have := hrowB rs ℓ; simp only [bnd]; omega
  have ht := Nat.lt_size_self D.tokens
  have hp := Nat.lt_size_self D.ports
  set st := Nat.size D.tokens
  set sp := Nat.size D.ports
  have e1 : 2 ^ st ≤ 2 ^ (st + sp + a + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : 2 ^ sp ≤ 2 ^ (st + sp + a + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e3 : 8 * 2 ^ a ≤ 2 * 2 ^ (st + sp + a + 2) := by
    have : 2 ^ (a + 2) ≤ 2 ^ (st + sp + a + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_add] at this
    omega
  have e4 : 2 ^ (st + sp + a + 4) = 4 * 2 ^ (st + sp + a + 2) := by
    rw [show st + sp + a + 4 = st + sp + a + 2 + 2 by omega, pow_add]; ring
  omega

/-- The row of the records of a legal node, with the digits of the node by the budget spent
since the root and the slack of its group. -/
theorem node_data (hBud : D.Budgeted budget slack α) {k : Node} (hk : D.NodeLegal root k) :
    ∃ c, D.row root k.records = some c ∧
      k.bits ≤ α * (budget root - budget c) + α * slack c k.code + Nat.size D.ports ∧
      k.records.length + budget c ≤ budget root := by
  obtain ⟨c, hc⟩ : ∃ c, D.row root k.records = some c := by
    cases k with
    | start i => exact ⟨root, rfl⟩
    | walk rs ℓ o => obtain ⟨-, c, hc, -⟩ := hk; exact ⟨c, hc⟩
    | chosen rs ℓ e => obtain ⟨-, c, hc, -⟩ := hk; exact ⟨c, hc⟩
    | arrived rs r => obtain ⟨-, c, hc, -⟩ := hk; exact ⟨c, hc⟩
    | pop rs ℓ n => obtain ⟨-, c, hc, -⟩ := hk; exact ⟨c, hc⟩
    | done rs => exact Option.isSome_iff_exists.mp hk.2
  exact ⟨c, hc, bits_le hBud hk hc, length_add_budget_le hBud hc⟩

/-- The numbers that the step and predecessor procedures pass have at most the digits of the
node. -/
theorem callBits_preBits_le (k : Node) : k.callBits ≤ k.bits ∧ k.preBits ≤ k.bits := by
  cases k with
  | walk rs ℓ o =>
    cases rs with
    | nil => cases ℓ <;> simp [Node.callBits, Node.preBits, Node.bits, Node.own, Node.records]
    | cons r rs =>
      cases ℓ with
      | zero => simp [Node.callBits, Node.preBits, Node.bits, Node.own, Node.records]; omega
      | succ => simp [Node.callBits, Node.preBits, Node.bits, Node.own, Node.records]
  | done rs =>
    cases rs <;> simp [Node.callBits, Node.preBits, Node.bits, Node.own, Node.records]
  | _ => simp [Node.callBits, Node.preBits, Node.bits, Node.own, Node.records]

include hBud hα hrep hsl hgr in
/-- **The digits of the local registers at a legal node** are linear in the budget of the root
row. -/
theorem szPre_le {B : ℕ} (hB : 7 ≤ B) {k : Node} (hk : D.NodeLegal root k) :
    D.szPre root B k ≤ szBound α (budget root) D.ports D.tokens B := by
  obtain ⟨c, hc, hbits, hlen⟩ := node_data hBud hk
  set ℓ := k.code
  have hMc : budget c ≤ budget root := by omega
  have ⟨hcb, hpb⟩ := callBits_preBits_le k
  have h1 := len_pk_le (D := D) (root := root) hB k
  have h2 := len_enc_nums_le k
  have h3 := Nums.len_le_of_lt_two_pow (bnd_lt hBud hα hrep hsl hgr (root := root) k)
  have h4 : α * slack c ℓ ≤ α * (budget c + 1) := Nat.mul_le_mul_left α (hsl c ℓ)
  have h5 : α * (budget root - budget c) + α * (budget c + 1) = α * (budget root + 1) := by
    rw [← mul_add]; congr 1; omega
  simp only [szPre, szBound]
  omega

end Bounds

end PositionDescent

/-- The scratch registers of the layout of the descent: every register but the cursor `cur` and
the node `node`. -/
def capZ (cur node j : ℕ) : Prop := j ≠ cur ∧ j ≠ node

section Layout

variable {κ : Type} {Lg cur node : ℕ}

private theorem width_le_of_lt {r : List ℕ} {t : ℕ} (h : ∀ v ∈ r, v < 2 ^ t) :
    width r ≤ r.length * (2 * t + 1) := by
  induction r with
  | nil => simp
  | cons a r ih =>
    have ha := Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow (h a List.mem_cons_self)
    have := ih fun v hv => h v (List.mem_cons_of_mem a hv)
    rw [width_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The global registers of the layout hold the cursor, the node and zeros, so their width is
bounded by their number and the digits of the cursor and the node. -/
theorem capLayout_width {pk : κ → ℕ} {g : List ℕ} {z : ℕ × κ} {t : ℕ}
    (h : EdgeR (LayoutRb Lg cur (capZ cur node)) node pk g z) (hx : z.1 < 2 ^ t)
    (hk : pk z.2 < 2 ^ t) : width g ≤ Lg * (2 * t + 1) := by
  refine (width_le_of_lt fun v hv => ?_).trans (by rw [h.1.1])
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have hg : g[j] = g.getD j 0 := by simp [List.getD_eq_getElem?_getD, hj]
  rw [hg]
  by_cases hc : j = cur
  · rw [hc, h.1.2.1]; exact hx
  by_cases hn : j = node
  · rw [hn, h.2]; exact hk
  · rw [h.1.2.2 j ⟨hc, hn⟩]; exact Nat.two_pow_pos t

end Layout

section Capped

open Matrix.HierarchyParams.H4RankEnvironment Cslib.RowCompression NormalizedMoments
  Matrix.FourthRootHierarchyParams PositionDescent

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin : ℕ} {base : Move ℕ} {low : RowCallData concreteParams.m → Move ℕ}
  {M₀ tokens : ℕ} {admits : ℕ → ℕ → Bool} {K : ℕ}

set_option hygiene false in
/-- The descent of the final positions with its starts below `K`, with the parameters of the
section. -/
local notation "𝒟" => capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K

/-- The bounds of a group of a row are those of a group of the row: the capacities and the
numbers of terms depend only on the group, and the codes beyond the last group name the first. -/
theorem capDescent_rep (r : DescentRow P) (ℓ : ℕ) :
    ∃ ℓ', ℓ' < (𝒟).groups r ∧ (𝒟).ordinals r ℓ = (𝒟).ordinals r ℓ' ∧
      (𝒟).terms r ℓ = (𝒟).terms r ℓ' := by
  have hg : 0 < groups r.budget := Nat.succ_pos _
  have he : r.group ℓ = r.group (min ℓ (groups r.budget - 1)) := by
    simp only [DescentRow.group]; omega
  refine ⟨min ℓ (groups r.budget - 1), by change _ < groups r.budget; omega, ?_, ?_⟩
  · change r.cap (r.group ℓ) = r.cap (r.group _)
    rw [he]
  · change descCount _ _ _ (dyadicSlack _ (r.group ℓ)) = descCount _ _ _ (dyadicSlack _ (r.group _))
    rw [he]

/-- **The digits of the local registers of the step and predecessor procedures of the capped
descent** at a legal node are linear in the budget of the root row. -/
theorem capDescent_szPre_le [NeZero N] {root : DescentRow P} {B : ℕ} (hB : 7 ≤ B)
    {k : PositionDescent.Node} (hk : (𝒟).NodeLegal root k) :
    (𝒟).szPre root B k ≤ szBound (descentDigits p.walk N tokens) root.budget K tokens B :=
  szPre_le capDescent_budgeted (by unfold descentDigits; omega) capDescent_rep
    (fun r _ => dyadicSlack_groups_le _ _) (fun r => Nat.succ_le_succ (Nat.log_le_self 2 _)) hB hk

variable {S : Spec} {Q : WithCalls} {w : List Bool} {W G : ℕ} {a : PreIdx} {Lg cur E : ℕ}
  {nRow : List PositionDescent.Record → ℕ → ℕ} {β A cR B : ℕ}

/-- **The edge procedure of the capped descent** meets
`Turing.CounterProgram.WithCalls.Tour.EdgeHyp` for the tour of the descent from the root row, with
cursors below `P`, starts at the ports below `K` (radix `B > K`, `B ≥ 7`, e.g. `max 7 (K + 1)`),
and the global registers in the layout that holds the cursor in register `cur`, the packed
node in register `a.node` and `0` elsewhere. It remains to give the row procedures (`hrow`,
`hpr`) with their budget (`hnRow`), the primitives, and the bodies of the step, predecessor and
edge procedures at their numbers; the widths `W` and `G` are linear in the budget of the root
row. -/
theorem capDescent_edgeHyp [NeZero N] (hbaseV : base.Valid tokens (· < P))
    (hlowV : ∀ R, (low R).Valid tokens (· < P)) (hN : N ≤ tokens)
    (hadm : ∀ x i, admits x i = true → i < compatibleCapacity concreteParams.K 1 0)
    (root : DescentRow P)
    (hrow : (𝒟).RowHyp root S Q w W G (· < P) (LayoutRb Lg cur (capZ cur a.node)) a.toDescentIdx
      B nRow)
    (hpr : (𝒟).PreRowHyp root S Q w W G (· < P) (LayoutRb Lg cur (capZ cur a.node)) a B nRow)
    (hnRow : ∀ {rs r ℓ}, (𝒟).row root rs = some r →
      nRow rs ℓ + β * r.slack ℓ ≤ A * r.budget + cR)
    (hβ : 128 * descentDigits p.walk N tokens ≤ β)
    (hnth : Q.prim a.nth = Nums.nthPrim) (hdrop : Q.prim a.drop = Nums.dropPrim)
    (hcons : Q.prim a.cons = Nums.consPrim) (hpair : Q.prim a.pair = Nums.pairPrim)
    (hunpair : Q.prim a.unpair = Nums.unpairPrim)
    (hB : 7 ≤ B) (hKB : K < B)
    (hbs : Q.body a.step = stepBody a.toDescentIdx B) (hbp : Q.body a.pre = preBody a B K)
    (hb : Q.body E = edgeBody a.toEdgeIdx B (.mul (.const (2 * B * B)) (.reg 1))
      ((𝒟).pk root B (.done [])))
    (hnode : a.node < Lg) (hcn : a.node ≠ cur)
    (hW : 16 * (2 * szBound (descentDigits p.walk N tokens) root.budget K tokens B + 1) ≤ W)
    (hG : Lg * (2 * (Nat.size P + szBound (descentDigits p.walk N tokens) root.budget K tokens B) +
      1) ≤ G) :
    let Rb := LayoutRb Lg cur (capZ cur a.node)
    let n := width [B + K + 8, B + K + 8] + 1 + (A * root.budget + cR +
      64 * descentDigits p.walk N tokens + 32 * Nat.size K + 32 * Nums.len tokens + 273)
    EdgeHyp (edgeSpec ((𝒟).tour root) ((𝒟).Legal root (· < P)) (· < P)
      (EdgeR Rb a.node ((𝒟).pk root B)) (EdgeRb Rb a.node) .start (.done []) port K n) Q w W G
      ((𝒟).tour root) ((𝒟).Legal root (· < P)) (· < P) (EdgeR Rb a.node ((𝒟).pk root B))
      (EdgeRb Rb a.node) .start (.done []) port K E n := by
  intro Rb n
  set S0 := szBound (descentDigits p.walk N tokens) root.budget K tokens B
  have hsz : ∀ {z : ℕ × PositionDescent.Node}, (𝒟).Legal root (· < P) z →
      (𝒟).szPre root B z.2 ≤ S0 :=
    fun hz => capDescent_szPre_le hB hz.2
  have hpk : ∀ {z : ℕ × PositionDescent.Node}, (𝒟).Legal root (· < P) z →
      (𝒟).pk root B z.2 < 2 ^ S0 := fun {z} hz =>
    lt_of_lt_of_le (Nums.lt_two_pow_len _) (Nat.pow_le_pow_right (by norm_num)
      ((show Nums.len ((𝒟).pk root B z.2) ≤ (𝒟).szPre root B z.2 by
        simp only [szPre]; omega).trans (hsz hz)))
  have hP : ∀ {x : ℕ}, x < P → x < 2 ^ (Nat.size P + S0) := fun hx =>
    lt_of_lt_of_le (hx.trans (Nat.lt_size_self P)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hRbw : ∀ {g x v}, Rb g x → Rb (write g a.node v) x := fun h =>
    h.write_node hnode hcn fun hz => hz.2 rfl
  have hfit : ∀ {g z}, EdgeR Rb a.node ((𝒟).pk root B) g z → (𝒟).Legal root (· < P) z →
      width g ≤ G := fun h hz =>
    (capLayout_width h (hP hz.1) ((hpk hz).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).trans hG
  have hfitb : ∀ {g x}, EdgeRb Rb a.node g x → x < P → width g ≤ G := fun {g x} h hx =>
    (capLayout_width (pk := fun _ : Unit => 0) (z := (x, ())) h (hP hx)
      (Nat.two_pow_pos _)).trans hG
  have hu : ∀ {g x x'}, Rb g x → Rb g x' → x = x' := fun h h' => h.unique h'
  have hsp : a.step ≠ a.pre := by
    intro h
    rw [h] at hbs
    have := hbs.symm.trans hbp
    simp [stepBody, preBody, startStep, preNone] at this
  obtain ⟨hn, hnP⟩ := capDescent_need (Lb := (· < P)) root hnRow hβ
  have hlB : Nums.len (B + K + 8) ≤ Nums.len B + 2 :=
    Nums.len_le_of_lt_two_pow (by have := Nums.lt_two_pow_len B; rw [pow_add]; omega)
  have hport : ∀ {z : ℕ × PositionDescent.Node}, (𝒟).Legal root (· < P) z → port z.2 < B := by
    rintro ⟨x, k⟩ hz
    cases k with
    | start i => exact lt_of_lt_of_le hz.2 hKB.le
    | _ => simp only [port]; omega
  have hWe : ∀ {z : ℕ × PositionDescent.Node}, (𝒟).Legal root (· < P) z →
      width [B + K + 8, B + K + 8, (𝒟).pk root B z.2] ≤ W := by
    intro z hz
    have h1 := Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow (Nums.lt_two_pow_len (B + K + 8))
    have h2 := Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow
      (Nums.lt_two_pow_len ((𝒟).pk root B z.2))
    have h3 := hsz hz
    simp only [width_cons, width_nil]
    simp only [szPre, szBound, S0] at h3 hW
    omega
  exact descent_edgeHyp (capDescent_valid hbaseV hlowV hN hadm root) hrow hpr hB hnth hdrop hcons
    hpair hunpair hRbw hfit hfitb (fun hz => le_trans (by have := hsz hz; omega) hW) hn hnP
    hu hbs hbp hsp (capDescent_hyp hbaseV hlowV hN hadm root) hport hb hWe

end Capped

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
