/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n.Deletion

/-!
# Normal form and Cases 1–5a of Lemma 4.2 for `4n - 9d` gate elimination

Every valid state `S` for a `d`-affine disperser with `d < S.a` either admits a step strictly
reducing `m + s` with `ΔW ≤ 9 Δa` (via deletions, moving an affine gate into the affine system,
or eliminating a degenerate pair, shared child, pair in an equation, or AND gate reading a paired
parameter), or else satisfies `State.Normal`:

* no movable affine gate (`¬ S.Movable`);
* no deletion `(D1)`–`(D4)` (`¬ S.DeletionAvailable`);
* every paired parameter has degree `1` (`¬ S.DegeneratePair`);
* partners share no child (`¬ S.PartnersShareChild`);
* no paired parameter occurs in the affine system (`¬ S.PairInSystem`);
* no non-affine gate reads a paired parameter alongside another parameter (`¬ S.AndOnPair`).

## Main definitions

* `Cslib.Circuits.Boolean.AffineDisperser4n.State.Movable`: an affine gate reading no gates.
* `Cslib.Circuits.Boolean.AffineDisperser4n.State.freshEqn`: a fresh equation name.
* `Cslib.Circuits.Boolean.AffineDisperser4n.State.DegeneratePair`: Case 2.
* `Cslib.Circuits.Boolean.AffineDisperser4n.State.PartnersShareChild`: Case 3.
* `Cslib.Circuits.Boolean.AffineDisperser4n.State.PairInSystem`: Case 4.
* `Cslib.Circuits.Boolean.AffineDisperser4n.State.AndOnPair`: Case 5a.
* `Cslib.Circuits.Boolean.AffineDisperser4n.State.Normal`: normal form of a state.

## Main results

* `Cslib.Circuits.Boolean.AffineDisperser4n.State.Valid.preparation_moveAffine`: moving an
  affine gate is a preparatory operation reducing `gates.card`.
* `Cslib.Circuits.Boolean.AffineDisperser4n.State.Valid.child_partner_ne_of_reads`,
  `Cslib.Circuits.Boolean.AffineDisperser4n.State.Valid.andOnPair_child_ne`: side conditions of
  Case 5a (a child of a partner is not the gate `G`, and a child of `q.partner w` is not the
  reader `K` when `K` is a child of `pr.partner p`).
* `Cslib.Circuits.Boolean.AffineDisperser4n.State.Valid.step_or_normal`: Cases 1–5a either yield
  a valid step with `ΔW ≤ 9 Δa` or prove `S.Normal`.

## References

* [O. S. Mishra and R. Santhanam, *An Explicit 4n - O(log n) Size Lower Bound against General
  Boolean Circuits*][MishraSanthanam2027] (submission PDF inaccessible with HTTP 1042; cited
  labels follow issue `#4322` and are unverified against the manuscript)
-/

public section

namespace Cslib.Circuits.Boolean.AffineDisperser4n

open Finset Cslib.BitString SemiCircuit AffineDisperserCore

namespace State

open AffineDisperserCore.State

variable {n : ℕ}

/-! ### Helper lemmas on pairs -/

private theorem bias_eq_of_mem {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {pr pr' : ZeroPair} (hpr : pr ∈ S.pairs) {p : ℕ} (hp : pr.Contains p) (hpr' : pr' ∈ S.pairs)
    (hp' : pr'.Contains p) : pr.bias p = pr'.bias p := by
  rw [hS.pair_unique hpr hpr' hp hp']

private theorem bias_partner_eq_of_mem {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {pr pr' : ZeroPair} (hpr : pr ∈ S.pairs) {p : ℕ} (hp : pr.Contains p) (hpr' : pr' ∈ S.pairs)
    (hr' : pr'.Contains (pr.partner p)) : pr.partnerBias p = pr'.bias (pr.partner p) := by
  rw [hS.pair_unique hpr' hpr hr' (pr.contains_partner hp)]
  exact (ZeroPair.bias_partner (hS.pair_mem pr hpr).2.2 hp).symm

private theorem Valid.reduction_fixConst_partner {S : State n} {f : BooleanFunction n}
    (hS : S.Valid f) {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p : ℕ} (hprp : pr.Contains p) :
    Reduction f S (S.fixConst (pr.partner p) (pr.partnerBias p)) {pr.partner p} [] [] :=
  Valid.reduction_fixConst hS (hS.mem_params_of_contains hpr (pr.contains_partner hprp))
    fun _ hpr' hcr => bias_partner_eq_of_mem hS hpr hprp hpr' hcr

private theorem fixConst_gate_eval_of_not_reads {S : State n} {G x : ℕ} {b : Bool}
    (hnot : ¬ (S.gate G).Reads x) (val : ℕ → Bool) :
    ((S.fixConst x b).gate G).eval val = (S.gate G).eval val := by
  rw [fixConst_gate, Gate.eval_subst_update (by simp [Lit.const])]
  exact Gate.eval_congr fun _ hi => Function.update_of_ne (fun h => hnot (by rwa [← h])) _ _

private theorem Reduction.fixConst {S S₁ : State n} {f : BooleanFunction n} {F : Finset ℕ}
    (hred : Reduction f S S₁ F [] []) {x : ℕ} (hx : x ∈ S₁.params) {b : Bool}
    (hb : ∀ pr' ∈ S₁.pairs, pr'.Contains x → b = pr'.bias x) :
    Reduction f S (S₁.fixConst x b) (insert x F) [] [] := by
  simpa only [Finset.union_singleton, List.nil_append] using
    hred.trans (Valid.reduction_fixConst hred.valid hx hb)

private theorem Deletable.fixConst {S : State n} {x : ℕ} {b : Bool} {N : ℕ ⊕ ℕ}
    (hN : S.Deletable N) : (S.fixConst x b).Deletable N := by
  rcases N with J | e
  · exact ⟨hN.1, Gate.degenerate_subst hN.2 _ _⟩
  · exact ⟨hN.1, Equation.card_subst_le.trans hN.2⟩

/-! ### Moving affine gates -/

/-- Whether `S` has an affine gate reading no gates, ready to be moved into the affine system. -/
@[expose] def Movable (S : State n) : Prop :=
  ∃ J ∈ S.gates, IsAffineOp (S.gate J).op ∧ ∀ i, (S.gate J).Reads i → i ∉ S.gates

/-- An equation identifier guaranteed not to belong to `S.eqns`. -/
@[expose] def freshEqn (S : State n) : ℕ :=
  if h : S.eqns.Nonempty then S.eqns.max' h + 1 else 0

/-- `S.freshEqn` is not an equation of `S`. -/
theorem freshEqn_notMem (S : State n) : S.freshEqn ∉ S.eqns := by
  unfold freshEqn
  split_ifs with h <;> intro hm
  · exact Nat.lt_irrefl _ ((Nat.lt_succ_self _).trans_le (Finset.le_max' S.eqns _ hm))
  · exact h ⟨_, hm⟩

/-- Moving an affine gate reading no gates is a preparatory operation reducing `gates.card`. -/
theorem Valid.preparation_moveAffine {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {J : ℕ} (hJ : J ∈ S.gates) (haff : IsAffineOp (S.gate J).op)
    (hin : ∀ i, (S.gate J).Reads i → i ∉ S.gates) :
    let S' := S.moveAffine J S.freshEqn
    Preparation f S S' ∧ S'.gates.card < S.gates.card := by
  have hm : S.MoveOK J S.freshEqn := ⟨hJ, freshEqn_notMem S, haff, hin⟩
  have hs : (S.moveAffine J S.freshEqn).s = S.s := moveAffine_size hm
  have hcard : (S.moveAffine J S.freshEqn).gates.card + 1 = S.gates.card := moveAffine_gates_card hm
  have h := W_add_le (S := S) (S' := S.moveAffine J S.freshEqn) (N := S.params)
    le_rfl le_rfl (fun _ => 0) (fun _ => 0) fun u hu => by
      rw [wt, wt, unpaired_congr (moveAffine_params S J _) (moveAffine_pairs S J _)]
      split_ifs
      exacts [Nat.add_le_add_right (weight_mono (moveAffine_deg_le hS hm hu)) 0, le_rfl]
  rw [hs, show (S.moveAffine J S.freshEqn).q = S.q from rfl] at h
  exact ⟨⟨hS.moveAffine hm, rfl, hs, rfl, by omega⟩, by omega⟩

/-! ### Case 2: Degenerate paired parameter -/

/-- A paired parameter whose degree is `0` or at least `2` (Case 2). -/
@[expose] def DegeneratePair (S : State n) : Prop :=
  ∃ p, S.Paired p ∧ (S.deg p = 0 ∨ 2 ≤ S.deg p)

/-- When no paired parameter is degenerate, every paired parameter has degree `1`. -/
theorem Paired.deg_eq_one {S : State n} (hndeg : ¬ S.DegeneratePair) {p : ℕ}
    (hp : S.Paired p) : S.deg p = 1 := by
  by_contra h
  exact hndeg ⟨p, hp, by omega⟩

private theorem Paired.children_eq_singleton {S : State n} (hndeg : ¬ S.DegeneratePair)
    {p : ℕ} (hp : S.Paired p) {H : ℕ ⊕ ℕ} (hH : H ∈ S.children p) : S.children p = {H} :=
  AffineDisperserCore.State.children_eq_singleton (Paired.deg_eq_one hndeg hp).le hH

private theorem step_of_reduction_wt_le {S S₂ : State n} {f : BooleanFunction n}
    (hS : S.Valid f) {F : Finset ℕ} {D T : List (ℕ ⊕ ℕ)}
    (hred : Reduction f S S₂ F D T) {p : ℕ} (hp_wt : S₂.wt p = 0)
    (gain : ℕ → ℕ) {G : ℕ}
    (hpt : ∀ u ∈ S.params \ F, u ≠ p → S₂.wt u ≤ S.wt u + gain u)
    (hgain : ∑ u ∈ S.params \ F, gain u ≤ G)
    (hF : F.card ≤ (S.pairsMeeting F).card + 2) (hne : 0 < F.card + D.length)
    (hW : 9 * F.card + G ≤ D.length + 12 * (S.pairsMeeting F).card + ∑ u ∈ F, S.wt u) :
    Step f S S₂ :=
  hred.step hS hF hne <| by
    have hW_le := hred.W_le (fun _ => 0) gain fun u hu =>
      if hup : u = p then by simp [hup, hp_wt] else hpt u hu hup
    simp only [Finset.sum_const_zero] at hW_le ⊢
    omega

/-- A reduction freeing one paired parameter `x` with partner `y` meets one pair and satisfies
`W' + |D| + 3 ≤ W + wt' y`. -/
private theorem Reduction.W_le_of_isPartner {S S' : State n} {f : BooleanFunction n} {x y : ℕ}
    {D T : List (ℕ ⊕ ℕ)} (h : Reduction f S S' {x} D T) (hS : S.Valid f)
    (hxy : S.IsPartner x y) :
    (S.pairsMeeting {x}).card = 1 ∧ S'.W + D.length + 3 ≤ S.W + S'.wt y := by
  have hk : (S.pairsMeeting {x}).card = 1 := by
    rw [hS.card_pairsMeeting_singleton x, ite_eq_left hxy.paired]
  have hW := h.W_le (fun _ => 0) (fun u => if u = y then S'.wt y else 0) fun u _ => by
    split_ifs with huy
    · simp [huy]
    · exact Nat.add_le_add_right (Reduction.wt_le h hS fun _ hx' hxu =>
        huy (hS.isPartner_unique (Finset.mem_singleton.1 hx' ▸ hxu) hxy)) 0
  simp only [Finset.sum_const_zero, Finset.sum_ite_eq', hk] at hW
  split_ifs at hW <;> exact ⟨hk, by omega⟩

/-- A reduction freeing one paired parameter `x` is a valid step once the new weight of its
partner `y` is at most `|D| + 3`. -/
private theorem Reduction.step_of_isPartner {S S' : State n} {f : BooleanFunction n} {x y : ℕ}
    {D T : List (ℕ ⊕ ℕ)} (h : Reduction f S S' {x} D T) (hS : S.Valid f)
    (hxy : S.IsPartner x y) (hy : S'.wt y ≤ D.length + 3) : Step f S S' := by
  obtain ⟨hk, hW⟩ := Reduction.W_le_of_isPartner h hS hxy
  refine h.step hS (by simp [hk]) (by simp) ?_
  rw [Finset.card_singleton, hk, config_ca]
  omega

private theorem partner_properties {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p : ℕ} (hprp : pr.Contains p) :
    pr.partner p ≠ p ∧ pr.Contains (pr.partner p) ∧ pr.partner p ∈ S.params ∧
      S.IsPartner (pr.partner p) p :=
  have hrp := pr.partner_ne (hS.pair_mem pr hpr).2.2 hprp
  have hprr := pr.contains_partner hprp
  ⟨hrp, hprr, hS.mem_params_of_contains hpr hprr, isPartner_of_contains hpr hprr hprp hrp⟩

/-- Fixing the partner of a paired parameter `p` of degree `0` to its bias gives a valid step with
`Δa = 0` and `ΔW ≤ 0` (Case 2). -/
theorem Valid.step_degeneratePair_zero {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p : ℕ} (hprp : pr.Contains p) (hp0 : S.deg p = 0) :
    Step f S (S.fixConst (pr.partner p) (pr.partnerBias p)) := by
  have hred := Valid.reduction_fixConst_partner hS hpr hprp
  have h0 := hred.wt_eq_zero_of_subset (u := p) (by simp [Finset.card_eq_zero.1 hp0]) (by simp)
  exact Reduction.step_of_isPartner hred hS (partner_properties hS hpr hprp).2.2.2 (by omega)

/-- Fixing a paired parameter `p` to its bias and deleting two distinct children `N₁ ≠ N₂` of `p`
gives a valid step with `Δa = 0` and `ΔW ≤ 0` (Case 2). -/
theorem Valid.step_degeneratePair_two {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p : ℕ} (hprp : pr.Contains p) {N₁ N₂ : ℕ ⊕ ℕ}
    (hN₁ : N₁ ∈ S.children p) (hN₂ : N₂ ∈ S.children p) (hN₁₂ : N₁ ≠ N₂) :
    Step f S (((S.fixConst p (pr.bias p)).deleteConstraint N₁).deleteConstraint N₂) := by
  have hred₁ := Valid.reduction_fixConst hS (hS.mem_params_of_contains hpr hprp)
    fun _ hpr' hcp => bias_eq_of_mem hS hpr hprp hpr' hcp
  have hred₂ := hred₁.valid.reduction_deleteConstraint (deletable_fixConst_child hS _ _ hN₁)
  have hred₃ := hred₂.valid.reduction_deleteConstraint <| hred₂.deletable N₂
    (by simp [hN₁₂.symm]) (deletable_fixConst_child hS _ _ hN₂)
  exact Reduction.step_of_isPartner ((hred₁.trans_delete hred₂).trans_delete hred₃) hS
    (partner_properties hS hpr hprp).2.2.2.symm <| by
      simpa [config_weightBound] using
        wt_le_bound (((S.fixConst p (pr.bias p)).deleteConstraint N₁).deleteConstraint N₂)
          (pr.partner p)

/-- Eliminating a degenerate paired parameter gives a valid step with `Δa = 0` and `ΔW ≤ 0`. -/
theorem Valid.step_of_degeneratePair {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hdeg : S.DegeneratePair) : ∃ S', Step f S S' := by
  obtain ⟨p, ⟨pr, hpr, hprp⟩, hp0 | hp2⟩ := hdeg
  · exact ⟨_, Valid.step_degeneratePair_zero hS hpr hprp hp0⟩
  · obtain ⟨N₁, hN₁, N₂, hN₂, hN₁₂⟩ := Finset.one_lt_card.1 hp2
    exact ⟨_, Valid.step_degeneratePair_two hS hpr hprp hN₁ hN₂ hN₁₂⟩

/-! ### Case 3: Partners sharing a child -/

/-- Two paired partners share a child (Case 3). -/
@[expose] def PartnersShareChild (S : State n) : Prop :=
  ∃ pr ∈ S.pairs, (S.children pr.fst ∩ S.children pr.snd).Nonempty

private theorem step_of_partnersShareChild_fix {S : State n} {f : BooleanFunction n}
    (hS : S.Valid f) {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p r G : ℕ} {b c : Bool}
    (hcp : pr.Contains p) (hcr : pr.Contains r) (hpr_ne : p ≠ r) (hb : pr.bias p = b)
    (hG : G ∈ S.gates) (hcrG : S.children r = {.inl G})
    (hconst : ∀ val, (S.gate G).eval (Function.update val p b) = c) :
    Step f S ((S.fixConst p b).deleteGate G (Lit.const c)) := by
  have hred₁ := Valid.reduction_fixConst hS (hS.mem_params_of_contains hpr hcp) fun _ hpr' hc =>
    hb ▸ bias_eq_of_mem hS hpr hcp hpr' hc
  have hred := hred₁.trans_delete <| hred₁.valid.reduction_deleteConst hG fun val _ _ => by
    rw [fixConst_gate, Gate.eval_subst_const]
    exact hconst val
  exact Reduction.step_of_isPartner hred hS (isPartner_of_contains hpr hcp hcr hpr_ne)
    ((hred.wt_eq_zero_of_subset (by simp [hcrG]) nofun).trans_le (Nat.zero_le _))

/-- The successor state of Case 3 for paired partners `pr.fst` and `pr.snd` sharing the child `H`.
For a gate `H = .inl G`, `φ` is the operation of `G` as a function of the values of `pr.fst` and
`pr.snd`. If `φ` does not depend on its second argument when the first is `pr.fstBias`, then
`pr.fst` is fixed to `pr.fstBias`; symmetrically for `pr.snd`. Otherwise `pr.fst` is restricted to
the literal of `pr.snd` that satisfies the pair, on which `G` is constant. In each case the now
constant gate `G` is deleted. For an equation `H = .inr e`, `pr.fst` is restricted to that literal
and `e` is deleted. -/
@[expose] def partnersShareChildStep (S : State n) (pr : ZeroPair) : ℕ ⊕ ℕ → State n
  | .inl G =>
    let φ : Bool → Bool → Bool := fun a b => (S.gate G).op
      (if (S.gate G).left = .node pr.fst then a else b)
      (if (S.gate G).right = .node pr.fst then a else b)
    if φ pr.fstBias false = φ pr.fstBias true then
      (S.fixConst pr.fst pr.fstBias).deleteGate G (Lit.const (φ pr.fstBias pr.sndBias))
    else if φ false pr.sndBias = φ true pr.sndBias then
      (S.fixConst pr.snd pr.sndBias).deleteGate G (Lit.const (φ pr.fstBias pr.sndBias))
    else
      (S.restrict pr.fst ⟨.node pr.snd, !(pr.fstBias ^^ pr.sndBias)⟩
        (S.pairsAvoid pr.fst)).deleteGate G (Lit.const (φ pr.fstBias (!pr.sndBias)))
  | .inr e =>
    (S.restrict pr.fst ⟨.node pr.snd, !(pr.fstBias ^^ pr.sndBias)⟩
      (S.pairsAvoid pr.fst)).deleteConstraint (.inr e)

private theorem step_partnersShareChild_inr {S : State n} {f : BooleanFunction n}
    (hS : S.Valid f) (hD3 : ∀ e ∈ S.eqns, 2 < (S.eqn e).terms.card)
    {pr : ZeroPair} (hpr : pr ∈ S.pairs) (hpr_ne : pr.fst ≠ pr.snd)
    {e : ℕ} (he : e ∈ S.eqns) (hep : pr.fst ∈ (S.eqn e).terms) (her : pr.snd ∈ (S.eqn e).terms)
    (hcpH : S.children pr.fst = {.inr e}) (hcrH : S.children pr.snd = {.inr e})
    (hred₁ : Reduction f S (S.restrict pr.fst ⟨.node pr.snd, !(pr.fstBias ^^ pr.sndBias)⟩
      (S.pairsAvoid pr.fst)) {pr.fst} [] []) :
    Step f S (S.partnersShareChildStep pr (.inr e)) := by
  set S₁ := S.restrict pr.fst ⟨.node pr.snd, !(pr.fstBias ^^ pr.sndBias)⟩ (S.pairsAvoid pr.fst)
  have hterms : (S₁.eqn e).terms = ((S.eqn e).terms.erase pr.fst).erase pr.snd :=
    Finset.ext fun i => by by_cases hir : i = pr.snd <;>
      simp [S₁, Equation.subst, hep, Finset.mem_symmDiff, hir, hpr_ne.symm, her]
  have hcard : (S.eqn e).terms.card = 3 := Nat.le_antisymm (hS.wf.card_terms_le e he) (hD3 e he)
  have hdel : S₁.Deletable (.inr e) := ⟨he, hterms ▸ Finset.card_erase_le.trans <| by
    rw [Finset.card_erase_of_mem hep, hcard]⟩
  have hcr1 : S₁.children pr.snd = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun
    | .inl K, hK =>
      let ⟨hKm, hKr⟩ := (SemiCircuit.inl_mem_children _).1 hK
      (Gate.reads_of_reads_subst hKr).elim
        (fun h => absurd ((SemiCircuit.inl_mem_children S.toSemiCircuit).2 ⟨hKm, h⟩)
          (by simp [hcrH]))
        (fun h => absurd ((SemiCircuit.inl_mem_children S.toSemiCircuit).2 ⟨hKm, h.1⟩)
          (by simp [hcpH]))
    | .inr e', he' => by
      obtain ⟨he'm, he'r⟩ := (SemiCircuit.inr_mem_children _).1 he'
      by_cases hp : pr.fst ∈ (S.eqn e').terms
      · have hEq : e' = e := by
          simpa [hcpH] using (SemiCircuit.inr_mem_children S.toSemiCircuit).2 ⟨he'm, hp⟩
        exact Finset.notMem_erase pr.snd _ (hterms ▸ hEq ▸ he'r)
      · simp only [S₁, restrict_eqn, Equation.subst, ite_eq_right hp] at he'r
        have hEq : e' = e := by
          simpa [hcrH] using (SemiCircuit.inr_mem_children S.toSemiCircuit).2 ⟨he'm, he'r⟩
        exact hp (hEq ▸ hep)
  have hred₂ := hred₁.valid.reduction_deleteConstraint hdel
  exact Reduction.step_of_isPartner (hred₁.trans_delete hred₂) hS
    (isPartner_of_contains hpr (Or.inl rfl) (Or.inr rfl) hpr_ne)
    ((hred₂.wt_eq_zero_of_subset (by simp [hcr1]) (by simp [hcr1])).trans_le (Nat.zero_le _))

/-- Eliminating a shared child `H` of paired partners by `S.partnersShareChildStep pr H` gives a
valid step with `Δa = 0` and `ΔW ≤ -4`, provided every paired parameter has degree `1` and every
equation has more than two terms. -/
theorem Valid.step_partnersShareChild_of {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hD3 : ∀ e ∈ S.eqns, 2 < (S.eqn e).terms.card) (hndeg : ¬ S.DegeneratePair)
    {pr : ZeroPair} (hpr : pr ∈ S.pairs) {H : ℕ ⊕ ℕ} (hHp : H ∈ S.children pr.fst)
    (hHr : H ∈ S.children pr.snd) : Step f S (S.partnersShareChildStep pr H) := by
  obtain ⟨hp_par, hr_par, hpr_ne⟩ := hS.pair_mem pr hpr
  have hcpH : S.children pr.fst = {H} :=
    Paired.children_eq_singleton hndeg ⟨pr, hpr, Or.inl rfl⟩ hHp
  have hcrH : S.children pr.snd = {H} :=
    Paired.children_eq_singleton hndeg ⟨pr, hpr, Or.inr rfl⟩ hHr
  have hred₁ : Reduction f S (S.restrict pr.fst ⟨.node pr.snd, !(pr.fstBias ^^ pr.sndBias)⟩
      (S.pairsAvoid pr.fst)) {pr.fst} [] [] :=
    Valid.reduction_restrict hS hp_par (fun | _, rfl => ⟨hr_par, hpr_ne.symm, by rw [hcpH, hcrH]⟩)
      fun pr₁ hpr₁ hc val => by
        rw [hS.pair_unique hpr₁ hpr hc (Or.inl rfl), ZeroPair.holds_iff_and_eq_false,
          Function.update_self, Function.update_of_ne hpr_ne.symm]
        dsimp only [Lit.eval, Arg.eval_node]
        cases pr.fstBias <;> cases pr.sndBias <;> cases val pr.snd <;> decide
  rcases H with G | e
  · obtain ⟨hG, hGp⟩ := (SemiCircuit.inl_mem_children _).1 hHp
    obtain ⟨_, hGr⟩ := (SemiCircuit.inl_mem_children _).1 hHr
    set φ : Bool → Bool → Bool := fun a b => (S.gate G).op
      (if (S.gate G).left = .node pr.fst then a else b)
      (if (S.gate G).right = .node pr.fst then a else b)
    have hφ (val : ℕ → Bool) : (S.gate G).eval val = φ (val pr.fst) (val pr.snd) := by
      rcases Gate.args_of_reads hpr_ne hGp hGr with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
        simp [φ, Gate.eval, hl, hr, hpr_ne.symm]
    dsimp only [partnersShareChildStep]
    by_cases h1 : φ pr.fstBias false = φ pr.fstBias true
    · rw [ite_eq_left h1]
      exact step_of_partnersShareChild_fix hS hpr (Or.inl rfl) (Or.inr rfl) hpr_ne
        (by simp [ZeroPair.bias]) hG hcrH fun val => by
          rw [hφ, Function.update_self, Function.update_of_ne hpr_ne.symm]
          cases val pr.snd <;> cases pr.sndBias <;> first | rfl | exact h1 | exact h1.symm
    · rw [ite_eq_right h1]
      by_cases h2 : φ false pr.sndBias = φ true pr.sndBias
      · rw [ite_eq_left h2]
        exact step_of_partnersShareChild_fix hS hpr (Or.inr rfl) (Or.inl rfl) hpr_ne.symm
          (by simp [ZeroPair.bias, hpr_ne]) hG hcpH fun val => by
            rw [hφ, Function.update_self, Function.update_of_ne hpr_ne]
            cases val pr.fst <;> cases pr.fstBias <;> first | rfl | exact h2 | exact h2.symm
      · rw [ite_eq_right h2]
        have hbool : ∀ (ψ : Bool → Bool → Bool) (a b v : Bool),
            ψ a false ≠ ψ a true → ψ false b ≠ ψ true b →
            ψ (v ^^ !(a ^^ b)) v = ψ a (!b) := by decide
        have hred := hred₁.trans_delete <| hred₁.valid.reduction_deleteConst hG fun val _ _ => by
          rw [restrict_gate, Gate.eval_subst_update (by simp [hpr_ne.symm]), hφ,
            Function.update_self, Function.update_of_ne hpr_ne.symm]
          simpa only [Lit.eval, Arg.eval_node] using
            hbool φ pr.fstBias pr.sndBias (val pr.snd) h1 h2
        exact Reduction.step_of_isPartner hred hS
          (isPartner_of_contains hpr (Or.inl rfl) (Or.inr rfl) hpr_ne)
          ((hred.wt_eq_zero_of_subset (by simp [hcrH]) nofun).trans_le (Nat.zero_le _))
  · exact step_partnersShareChild_inr hS hD3 hpr hpr_ne ((SemiCircuit.inr_mem_children _).1 hHp).1
      ((SemiCircuit.inr_mem_children _).1 hHp).2 ((SemiCircuit.inr_mem_children _).1 hHr).2
      hcpH hcrH hred₁

/-- Eliminating a shared child of paired partners gives a valid step with `Δa = 0` and
`ΔW ≤ -4`. -/
theorem Valid.step_of_partnersShareChild {S : State n} {f : BooleanFunction n}
    (hS : S.Valid f) (hndel : ¬ S.DeletionAvailable) (hndeg : ¬ S.DegeneratePair)
    (hsh : S.PartnersShareChild) : ∃ S', Step f S S' := by
  obtain ⟨pr, hpr, H, hH⟩ := hsh
  exact ⟨_, Valid.step_partnersShareChild_of hS
    (fun e he => Nat.lt_of_not_ge fun hle => hndel (Or.inr (Or.inr (Or.inl ⟨e, he, hle⟩))))
    hndeg hpr (Finset.mem_inter.1 hH).1 (Finset.mem_inter.1 hH).2⟩

/-! ### Case 4: Paired parameter in an affine equation -/

/-- A paired parameter occurring in an affine equation (Case 4). -/
@[expose] def PairInSystem (S : State n) : Prop :=
  ∃ p, S.Paired p ∧ ∃ e ∈ S.eqns, p ∈ (S.eqn e).terms

private theorem partnersShareChild_of_mem_children {n} {S : State n}
    {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p r : ℕ} (hprp : pr.Contains p) (hprr : pr.Contains r)
    (hrp : r ≠ p) {H : ℕ ⊕ ℕ} (hHp : H ∈ S.children p) (hHr : H ∈ S.children r) :
    S.PartnersShareChild :=
  ⟨pr, hpr, H, Finset.mem_inter.2 <| by
    rcases hprp with h1 | h1 <;> rcases hprr with h2 | h2 <;>
      first | exact absurd (h1.symm.trans h2) hrp.symm | (rw [h1, h2]; exact ⟨‹_›, ‹_›⟩)⟩

/-- Case 4, concretely and without a disperser hypothesis. Let `p` be a paired parameter occurring
in the equation `e` and not read by the output, and `Hr` a child of its partner. Fixing the partner
to its pair bias and deleting `Hr` gives `S₂`, in which `p` is unpaired with children among
`{.inr e}`. If `p` has degree `0` in `S₂`, then `S₂` is a step; otherwise unit-deleting `p` with
any auxiliary variable `Q` affine in parameters containing `p` is a step. -/
theorem Valid.step_pairInSystem_of {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hndeg : ¬ S.DegeneratePair) (hnsh : ¬ S.PartnersShareChild) {pr : ZeroPair}
    (hpr : pr ∈ S.pairs) {p e : ℕ} (hprp : pr.Contains p) (he : e ∈ S.eqns)
    (hpe : p ∈ (S.eqn e).terms) (hout : ¬ S.out.Reads p) {Hr : ℕ ⊕ ℕ}
    (hHr : Hr ∈ S.children (pr.partner p)) :
    let S₂ := (S.fixConst (pr.partner p) (pr.partnerBias p)).deleteConstraint Hr
    S₂.Valid f ∧ p ∈ S₂.unpaired ∧ S₂.children p ⊆ {.inr e} ∧ (S₂.deg p = 0 → Step f S S₂) ∧
      (S₂.deg p ≠ 0 → ∀ Q c T, Q ∈ S₂.aux → S₂.AffineIn Q c T → p ∈ T →
        Step f S ((S₂.swap p Q c T).dropEqn e p)) := by
  intro S₂
  obtain ⟨hrp, hprr, -, hpart⟩ := partner_properties hS hpr hprp
  have hp_ch : S.children p = {.inr e} := Paired.children_eq_singleton hndeg ⟨pr, hpr, hprp⟩
    ((SemiCircuit.inr_mem_children _).2 ⟨he, hpe⟩)
  have hHr_ne : Hr ≠ .inr e := fun heq => hnsh
    (partnersShareChild_of_mem_children hpr hprp hprr hrp (by simp [hp_ch, heq]) hHr)
  have hred₁ := Valid.reduction_fixConst_partner hS hpr hprp
  have hdel := deletable_fixConst_child hS (S.pairsAvoid (pr.partner p)) (pr.partnerBias p) hHr
  have hred : Reduction f S S₂ {pr.partner p} [Hr] [Hr] :=
    hred₁.trans_delete (hred₁.valid.reduction_deleteConstraint hdel)
  have hp_unp₂ : p ∈ S₂.unpaired := (hred.mem_unpaired_iff hS).2
    ⟨hS.mem_params_of_contains hpr hprp, by simpa using hrp.symm,
      Or.inr ⟨_, Finset.mem_singleton_self _, hpart⟩⟩
  have hchp₂ : S₂.children p ⊆ {.inr e} :=
    (hred.children_subset (mem_unpaired.1 hp_unp₂).1 (by simpa [hp_ch] using hHr_ne)).trans
      (hp_ch ▸ Finset.sdiff_subset)
  have hout₂ : ¬ S₂.out.Reads p := fun h => by
    let S₁ := S.fixConst (pr.partner p) (pr.partnerBias p)
    have h1 : S₁.out.Reads p ∨ Hr ∈ S₁.children p := by
      rcases Hr with J | e'
      · exact (Lit.reads_of_reads_subst
          (show (S₁.out.subst J (S₁.gate J).lit).Reads p from h)).imp_right
          fun hr => (SemiCircuit.inl_mem_children _).2 ⟨hdel.1, Gate.reads_of_lit_reads hr.2⟩
      · dsimp only [S₂, deleteConstraint] at h
        split_ifs at h with hA hR
        · exact (Lit.reads_of_reads_subst
            (show (S₁.out.subst _ ⟨.node _, _⟩).Reads p from h)).imp_right
            fun ⟨_, hr⟩ => Arg.node.inj hr ▸ (SemiCircuit.inr_mem_children _).2
              ⟨hdel.1, Finset.mem_of_mem_erase (Finset.min'_mem _ hR)⟩
        · exact (Lit.reads_of_reads_subst
            (show (S₁.out.subst _ (Lit.const _)).Reads p from h)).imp_right
            fun hr => by simp [Lit.Reads, Lit.const] at hr
        · exact Or.inl h
    exact h1.elim
      (fun h => hout <| (Lit.reads_of_reads_subst (show (S.out.subst _ _).Reads p from h)).elim id
        fun hr => by simp [Lit.Reads, Lit.const] at hr)
      (fun h => hHr_ne (by simpa [S₁, fixConst_children S _ hrp.symm, hp_ch] using h))
  refine ⟨hred.valid, hp_unp₂, hchp₂, fun h0 =>
      Reduction.step_of_isPartner hred hS hpart (by simp [wt_of_mem hp_unp₂, h0, weight_zero]),
    fun h0 Q c T hQ haff hpT => ?_⟩
  obtain ⟨hS₃, hm₃, hs₃, -, ha₃, hW₃⟩ := Valid.unitDelete hred.valid hp_unp₂
    ((Finset.card_pos.1 (Nat.pos_of_ne_zero h0)).subset_singleton_iff.1 hchp₂) hout₂ hQ haff hpT
  obtain ⟨hk, hW₂⟩ := Reduction.W_le_of_isPartner hred hS hpart
  have ha_rel := hred.a_add hS
  have hm_rel := hred.m_add
  have hs_rel := hred.s_add
  have hwt_le : S₂.wt p ≤ 5 := config_weightBound ▸ S₂.wt_le_bound p
  simp only [hk, Finset.card_singleton, List.length_singleton] at ha_rel hm_rel hs_rel hW₂
  exact ⟨hS₃, by omega, by omega, by omega, by dsimp only; omega⟩

/-- Eliminating a paired parameter in an equation (and unit-deleting if its partner's degree
stays `1`) gives a valid step with `Δa = 0` and `ΔW ≤ 0`. -/
theorem Valid.step_of_pairInSystem {S : State n} {f : BooleanFunction n} {d : ℕ}
    (hS : S.Valid f) (hf : IsAffineDisperser f d) (ha : d < S.a)
    (hndeg : ¬ S.DegeneratePair) (hnsh : ¬ S.PartnersShareChild)
    (hsys : S.PairInSystem) : ∃ S', Step f S S' := by
  obtain ⟨p, ⟨pr, hpr, hprp⟩, e, he, hpe⟩ := hsys
  obtain ⟨Hr, hHr⟩ :=
    Finset.card_eq_one.1 (Paired.deg_eq_one hndeg ⟨pr, hpr, pr.contains_partner hprp⟩)
  obtain ⟨hS₂, hp₂, hch₂, h0, h1⟩ := Valid.step_pairInSystem_of hS hndeg hnsh hpr hprp he hpe
    (Valid.not_out_reads_param hS hf ha (hS.mem_params_of_contains hpr hprp))
    (hHr ▸ Finset.mem_singleton_self Hr)
  by_cases hd : ((S.fixConst (pr.partner p) (pr.partnerBias p)).deleteConstraint Hr).deg p = 0
  · exact ⟨_, h0 hd⟩
  · obtain ⟨N, hN⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hd)
    obtain ⟨he₂, hpe₂⟩ := (SemiCircuit.inr_mem_children _).1 (Finset.mem_singleton.1 (hch₂ hN) ▸ hN)
    obtain ⟨Q, hQ, c, T, haff, hpT⟩ :=
      SemiCircuit.exists_affineIn_of_mem_terms hS₂.wf (mem_unpaired.1 hp₂).1 he₂ hpe₂
    exact ⟨_, h1 hd Q c T hQ haff hpT⟩

/-! ### Case 5a: Non-affine gate reading a paired parameter and another parameter -/

/-- A non-affine gate reading a paired parameter `p` and another parameter `w ≠ p` (Case 5a). -/
@[expose] def AndOnPair (S : State n) : Prop :=
  ∃ G ∈ S.gates, ¬ IsAffineOp (S.gate G).op ∧
    ∃ p w, S.Paired p ∧ w ∈ S.params ∧ p ≠ w ∧ (S.gate G).Reads p ∧ (S.gate G).Reads w

/-- When partners share no child, a child `Hr` of the partner of the paired parameter `p` is not
a gate `G` reading `p` (the side condition `Hr ≠ .inl G` of Case 5a). -/
theorem Valid.child_partner_ne_of_reads {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hnsh : ¬ S.PartnersShareChild) {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p : ℕ}
    (hprp : pr.Contains p) {G : ℕ} (hG : G ∈ S.gates) (hGp : (S.gate G).Reads p) {Hr : ℕ ⊕ ℕ}
    (hHr : Hr ∈ S.children (pr.partner p)) : Hr ≠ .inl G := fun he => by
  obtain ⟨hrp, hprr, -, -⟩ := partner_properties hS hpr hprp
  exact hnsh <| partnersShareChild_of_mem_children hpr hprp hprr hrp
    ((SemiCircuit.inl_mem_children _).2 ⟨hG, hGp⟩) (he ▸ hHr)

/-- A gate reading the paired parameter `p` does not read the partner of `p`, when partners share
no child. -/
private theorem ne_partner_of_reads {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hnsh : ¬ S.PartnersShareChild) {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p w : ℕ}
    (hprp : pr.Contains p) {G : ℕ} (hG : G ∈ S.gates) (hGp : (S.gate G).Reads p)
    (hGw : (S.gate G).Reads w) : w ≠ pr.partner p := fun he =>
  Valid.child_partner_ne_of_reads hS hnsh hpr hprp hG hGp (Hr := .inl G)
    ((SemiCircuit.inl_mem_children _).2
      ⟨hG, show (S.gate G).Reads (pr.partner p) from he ▸ hGw⟩) rfl

/-- The partner of a paired parameter `w` is neither `p` nor the partner of `p`, when `w` is
neither of the two. -/
private theorem partner_ne_of_andOnPair {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {pr q : ZeroPair} (hpr : pr ∈ S.pairs) (hq : q ∈ S.pairs) {p w : ℕ} (hprp : pr.Contains p)
    (hqw : q.Contains w) (hpw : p ≠ w) (hwr : w ≠ pr.partner p) :
    q.partner w ≠ pr.partner p ∧ q.partner w ≠ p := by
  obtain ⟨hrp, hprr, -, hpart⟩ := partner_properties hS hpr hprp
  obtain ⟨-, hqw', -, hw_part⟩ := partner_properties hS hq hqw
  have hq_ne : q ≠ pr := fun he => by
    subst he
    grind [ZeroPair.Contains]
  exact ⟨fun he => hq_ne (hS.pair_unique hq hpr (he ▸ hqw') hprr),
    fun he => hwr (hS.isPartner_unique (he ▸ hw_part) hpart.symm)⟩

/-- A gate `G` reading the parameter `p` of the pair `pr` and the parameter `w ≠ p` of the pair
`q` does not read the partner of `w`, when partners share no child: a gate reads at most two
names. -/
private theorem not_reads_partner_of_andOnPair {S : State n} {f : BooleanFunction n}
    (hS : S.Valid f) (hnsh : ¬ S.PartnersShareChild) {G : ℕ} (hG : G ∈ S.gates)
    {pr q : ZeroPair} (hpr : pr ∈ S.pairs) (hq : q ∈ S.pairs) {p w : ℕ} (hprp : pr.Contains p)
    (hqw : q.Contains w) (hpw : p ≠ w) (hGp : (S.gate G).Reads p) (hGw : (S.gate G).Reads w) :
    ¬ (S.gate G).Reads (q.partner w) := fun hr =>
  (Gate.eq_or_eq_of_reads hpw hGp hGw hr).elim
    (partner_ne_of_andOnPair hS hpr hq hprp hqw hpw
      (ne_partner_of_reads hS hnsh hpr hprp hG hGp hGw)).2
    (partner_properties hS hq hqw).1

/-- The third constraint of Case 5a. Let the gate `G` read the parameter `p` of the pair `pr` and
the parameter `w ≠ p` of the pair `q`, let the gate `K` read `G`, and let `Hw'` be a child of
`q.partner w`. When partners share no child, `Hw'` is not `G`, and it is not `K` when `K` is a
child of `pr.partner p`: a gate reads at most two names. -/
theorem Valid.andOnPair_child_ne {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hnsh : ¬ S.PartnersShareChild) {G : ℕ} (hG : G ∈ S.gates) {pr q : ZeroPair}
    (hpr : pr ∈ S.pairs) (hq : q ∈ S.pairs) {p w : ℕ} (hprp : pr.Contains p)
    (hqw : q.Contains w) (hpw : p ≠ w) (hGp : (S.gate G).Reads p) (hGw : (S.gate G).Reads w)
    {K : ℕ} (hKr : (S.gate K).Reads G) {Hw' : ℕ ⊕ ℕ} (hHw' : Hw' ∈ S.children (q.partner w)) :
    Hw' ≠ .inl G ∧ (.inl K ∈ S.children (pr.partner p) → Hw' ≠ .inl K) := by
  have hGne {x : ℕ} (hx : x ∈ S.params) : G ≠ x :=
    fun h => hS.wf.notMem_gates_of_mem_params hx (h ▸ hG)
  exact ⟨fun he => not_reads_partner_of_andOnPair hS hnsh hG hpr hq hprp hqw hpw hGp hGw
      ((SemiCircuit.inl_mem_children _).1 (he ▸ hHw')).2,
    fun hK he => (Gate.eq_or_eq_of_reads (hGne (partner_properties hS hpr hprp).2.2.1) hKr
      ((SemiCircuit.inl_mem_children _).1 hK).2
      ((SemiCircuit.inl_mem_children _).1 (he ▸ hHw')).2).elim
      (fun h => hGne (partner_properties hS hq hqw).2.2.1 h.symm)
      (partner_ne_of_andOnPair hS hpr hq hprp hqw hpw
        (ne_partner_of_reads hS hnsh hpr hprp hG hGp hGw)).1⟩

/-- The successor in Case 5a. A non-affine gate `G` reads the parameter `p` of the pair `pr` and
the parameter `w`, and becomes the constant `c` once `w = b`. Fix the partner of `p` to its
partner bias.
* When `w` is unpaired (`prw = none`) or paired in `q` with matching bias `b = q.bias w`, fix
  `w := b`, delete `G` as `Lit.const c`, and delete `Hr` (the child of `pr.partner p`).
* When `w` lies in `prw = some q` with opposite bias `b ≠ q.bias w`, also fix `q.partner w` to its
  partner bias, fix `w := b`, delete `G` as `Lit.const c`, delete the gate `K` reading `G`, and
  delete `if Hr = .inl K then Hw' else Hr` (a third distinct constraint, since a binary gate `K`
  reading `G` cannot also read both `pr.partner p` and `q.partner w`). -/
@[expose] def andOnPairStep (S : State n) (G : ℕ) (pr : ZeroPair) (p w : ℕ)
    (prw : Option ZeroPair) (b c : Bool) (Hr : ℕ ⊕ ℕ) (K : ℕ) (Hw' : ℕ ⊕ ℕ) : State n :=
  let S₁ := S.fixConst (pr.partner p) (pr.partnerBias p)
  match prw with
  | some q =>
    if b = q.bias w then
      ((S₁.fixConst w b).deleteGate G (Lit.const c)).deleteConstraint Hr
    else
      let S₂ := (S₁.fixConst (q.partner w) (q.partnerBias w)).fixConst w b
      let Hstar := if Hr = .inl K then Hw' else Hr
      ((S₂.deleteGate G (Lit.const c)).deleteConstraint (.inl K)).deleteConstraint Hstar
  | none =>
    ((S₁.fixConst w b).deleteGate G (Lit.const c)).deleteConstraint Hr

private theorem andOnPair_fix_w_reduction {S S_pre : State n} {f : BooleanFunction n}
    {F_pre : Finset ℕ} (hred_pre : Reduction f S S_pre F_pre [] [])
    {G p w : ℕ} (hG : G ∈ S_pre.gates) (hcpG : S.children p = {.inl G})
    {Hr : ℕ ⊕ ℕ} (hHr_ne : Hr ≠ .inl G) {b c : Bool}
    (hdel_Hr : S_pre.Deletable Hr) (hw_par : w ∈ S_pre.params)
    (hS_preG : ∀ val, (S_pre.gate G).eval val = (S.gate G).eval val)
    (hbc : ∀ val : ℕ → Bool, val w = b → (S.gate G).eval val = c)
    (hb_w : ∀ pr' ∈ S_pre.pairs, pr'.Contains w → b = pr'.bias w) :
    Reduction f S (((S_pre.fixConst w b).deleteGate G (Lit.const c)).deleteConstraint Hr)
      (insert w F_pre) [.inl G, Hr] [Hr] ∧
      (((S_pre.fixConst w b).deleteGate G (Lit.const c)).deleteConstraint Hr).wt p = 0 := by
  have hred_fix := Reduction.fixConst hred_pre hw_par hb_w
  have hred₂ := hred_fix.valid.reduction_deleteConst hG fun val _ _ => by
    rw [fixConst_gate, Gate.eval_subst_update (by simp [Lit.const]), hS_preG]
    exact hbc _ (by simp [Lit.eval_const])
  have hred := (hred_fix.trans_delete hred₂).trans_delete <|
    hred₂.valid.reduction_deleteConstraint <|
      hred₂.deletable Hr (by simpa using hHr_ne) (Deletable.fixConst hdel_Hr)
  simp only [List.nil_append] at hred
  exact ⟨hred, hred.wt_eq_zero_of_subset (by simp [hcpG]) fun N hN hpN =>
    hHr_ne (by simpa [List.mem_singleton.1 hN, hcpG] using hpN)⟩

private theorem card_pairsMeeting_pair {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {p x r : ℕ} (hpx : p ≠ x) (hxr : x ≠ r) (hpr_part : S.IsPartner p r) (hpr' : S.Paired r) :
    (S.pairsMeeting {x, r}).card = 1 + if S.Paired x then 1 else 0 := by
  rw [hS.card_pairsMeeting_insert (Finset.notMem_singleton.2 hxr) (fun y hy =>
      Finset.mem_singleton.1 hy ▸ fun h => hpx (hS.isPartner_unique_right hpr_part h)),
    hS.card_pairsMeeting_singleton r, ite_eq_left hpr']

private theorem step_andOnPair_some_eq {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {G p w : ℕ} {pr pr_w : ZeroPair} (hpr : pr ∈ S.pairs) (hprp : pr.Contains p)
    (hpr_w : pr_w ∈ S.pairs) (hpr_w_c : pr_w.Contains w)
    (hG : G ∈ S.gates) (hpw : p ≠ w) (hwr : w ≠ pr.partner p)
    (hpr_part : S.IsPartner p (pr.partner p)) (hw_part : S.IsPartner (pr_w.partner w) w)
    (hcpG : S.children p = {.inl G}) {Hr : ℕ ⊕ ℕ} (hHr_ne : Hr ≠ .inl G) {b c : Bool}
    (hb_eq : b = pr_w.bias w) (hred_r : Reduction f S (S.fixConst (pr.partner p) (pr.partnerBias p))
      {pr.partner p} [] [])
    (hdel_Hr₁ : (S.fixConst (pr.partner p) (pr.partnerBias p)).Deletable Hr)
    (hw_par₁ : w ∈ (S.fixConst (pr.partner p) (pr.partnerBias p)).params)
    (hS₁G : ∀ val, ((S.fixConst (pr.partner p) (pr.partnerBias p)).gate G).eval val =
      (S.gate G).eval val)
    (hbc : ∀ val : ℕ → Bool, val w = b → (S.gate G).eval val = c) :
    Step f S ((((S.fixConst (pr.partner p) (pr.partnerBias p)).fixConst w b).deleteGate G
      (Lit.const c)).deleteConstraint Hr) := by
  obtain ⟨hred, hp_wt₃⟩ := andOnPair_fix_w_reduction hred_r hG hcpG hHr_ne hdel_Hr₁ hw_par₁ hS₁G
    hbc fun _ hpr' hc =>
      hb_eq.trans (bias_eq_of_mem hS hpr_w hpr_w_c (Finset.mem_filter.1 hpr').1 hc)
  have hk : (S.pairsMeeting {w, pr.partner p}).card = 2 := by
    rw [card_pairsMeeting_pair hS hpw hwr hpr_part ⟨pr, hpr, pr.contains_partner hprp⟩,
      ite_eq_left ⟨pr_w, hpr_w, hpr_w_c⟩]
  refine step_of_reduction_wt_le hS hred hp_wt₃
    (fun u => if u = pr_w.partner w then 5 else 0) (G := 5)
    (fun u _ hup => ?_) (by rw [Finset.sum_ite_eq']; split_ifs <;> omega)
    (by simp [Finset.card_pair hwr, hk]) (by simp) (by simp [Finset.card_pair hwr, hk]; omega)
  split_ifs with huw'
  · exact (wt_le_bound _ _).trans (Nat.le_add_left _ _)
  · exact Reduction.wt_le hred hS fun x hx hxu => (Finset.mem_insert.1 hx).elim
      (fun h => huw' (hS.isPartner_unique_right (h ▸ hxu).symm hw_part))
      (fun h => hup (hS.isPartner_unique_right (Finset.mem_singleton.1 h ▸ hxu).symm hpr_part))

private theorem step_andOnPair_some_ne {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hnsh : ¬ S.PartnersShareChild) {G p w : ℕ} {pr pr_w : ZeroPair} (hpr : pr ∈ S.pairs)
    (hprp : pr.Contains p) (hpr_w : pr_w ∈ S.pairs) (hpr_w_c : pr_w.Contains w)
    (hG : G ∈ S.gates) (hpw : p ≠ w) (hwr : w ≠ pr.partner p) (hGp : (S.gate G).Reads p)
    (hGw : (S.gate G).Reads w) (hpr_part : S.IsPartner p (pr.partner p))
    (hww' : pr_w.partner w ≠ w) (hpr_w_c' : pr_w.Contains (pr_w.partner w))
    (hrpar : pr.partner p ∈ S.params) (hwpar : w ∈ S.params)
    (hw'_par : pr_w.partner w ∈ S.params) (hw_part : S.IsPartner (pr_w.partner w) w)
    (hrw' : pr_w.partner w ≠ pr.partner p) (hpw' : pr_w.partner w ≠ p)
    (hcpG : S.children p = {.inl G}) {Hr : ℕ ⊕ ℕ} (hHr : Hr ∈ S.children (pr.partner p))
    (hHr_ne : Hr ≠ .inl G) {K : ℕ} (hK : K ∈ S.gates) (hKr : (S.gate K).Reads G)
    {Hw' : ℕ ⊕ ℕ} (hHw' : Hw' ∈ S.children (pr_w.partner w)) {b c : Bool}
    (hred_r : Reduction f S (S.fixConst (pr.partner p) (pr.partnerBias p)) {pr.partner p} [] [])
    (hdel_Hr₁ : (S.fixConst (pr.partner p) (pr.partnerBias p)).Deletable Hr)
    (hw_par₁ : w ∈ (S.fixConst (pr.partner p) (pr.partnerBias p)).params)
    (hS₁G : ∀ val, ((S.fixConst (pr.partner p) (pr.partnerBias p)).gate G).eval val =
      (S.gate G).eval val)
    (hbc : ∀ val : ℕ → Bool, val w = b → (S.gate G).eval val = c) :
    Step f S (((((S.fixConst (pr.partner p) (pr.partnerBias p)).fixConst (pr_w.partner w)
      (pr_w.partnerBias w)).fixConst w b).deleteGate G (Lit.const c)).deleteConstraint (.inl K)
      |>.deleteConstraint (if Hr = .inl K then Hw' else Hr)) := by
  set r := pr.partner p
  set w' := pr_w.partner w
  set S₁ := S.fixConst r (pr.partnerBias p)
  have hred_pre := Reduction.fixConst hred_r (Finset.mem_erase.2 ⟨hrw', hw'_par⟩) fun _ hpr' hc =>
    bias_partner_eq_of_mem hS hpr_w hpr_w_c (Finset.mem_filter.1 hpr').1 hc
  have hred_fix := Reduction.fixConst (b := b) hred_pre (Finset.mem_erase.2 ⟨hww'.symm, hw_par₁⟩)
    fun pr' hpr' hcw => by
      simp only [S₁, fixConst_pairs, pairsAvoid, Finset.mem_filter] at hpr'
      exact absurd (hS.pair_unique hpr'.1.1 hpr_w hcw hpr_w_c ▸ hpr_w_c') hpr'.2
  have hred_G := hred_fix.valid.reduction_deleteConst hG fun val _ _ => by
    rw [fixConst_gate, Gate.eval_subst_update (by simp [Lit.const]),
      fixConst_gate_eval_of_not_reads (S := S₁) (fun hr =>
        not_reads_partner_of_andOnPair hS hnsh hG hpr hpr_w hprp hpr_w_c hpw hGp hGw <|
          (Gate.reads_subst_of_ne hrw' (by simp [Lit.const])).1 hr), hS₁G]
    exact hbc _ (by simp [Lit.eval_const])
  have hKG : K ≠ G := fun he => hS.not_reads_self hK (he ▸ hKr)
  have hGne {x : ℕ} (hx : x ∈ S.params) : G ≠ x :=
    fun h => hS.wf.notMem_gates_of_mem_params hx (h ▸ hG)
  have hred_K := hred_G.valid.reduction_deleteConstraint <| deletable_deleteGate_child c hK hKG <|
    (Gate.reads_subst_of_ne (hGne hwpar) (by simp [Lit.const])).2 <|
      (Gate.reads_subst_of_ne (hGne hw'_par) (by simp [Lit.const])).2 <|
        (Gate.reads_subst_of_ne (hGne hrpar) (by simp [Lit.const])).2 hKr
  let Hstar : ℕ ⊕ ℕ := if Hr = .inl K then Hw' else Hr
  obtain ⟨hHw'_ne_G, hHw'_ne_K⟩ :=
    Valid.andOnPair_child_ne hS hnsh hG hpr hpr_w hprp hpr_w_c hpw hGp hGw hKr hHw'
  have hHstar_ne : Hstar ≠ .inl G ∧ Hstar ≠ .inl K :=
    if hHrK : Hr = .inl K then
      ⟨by simp [Hstar, hHrK, hHw'_ne_G], by simp [Hstar, hHrK, hHw'_ne_K (hHrK ▸ hHr)]⟩
    else ⟨by simp [Hstar, hHrK, hHr_ne], by simp [Hstar, hHrK]⟩
  have hred := ((hred_fix.trans_delete hred_G).trans_delete hred_K).trans_delete <|
    hred_K.valid.reduction_deleteConstraint <| hred_K.deletable Hstar (by simp [hHstar_ne.2]) <|
      hred_G.deletable Hstar (by simpa using hHstar_ne.1) <| Deletable.fixConst <| by
        dsimp only [Hstar]
        split_ifs
        · exact deletable_fixConst_child hred_r.valid _ _ (by rwa [fixConst_children S _ hrw'])
        · exact Deletable.fixConst hdel_Hr₁
  simp only [List.nil_append, List.singleton_append] at hred
  have hp_wt := hred.wt_eq_zero_of_subset (u := p) (by simp [hcpG]) fun N hN hpN => by
    obtain rfl : N = .inl G := by simpa [hcpG] using hpN
    simp [hKG.symm, hHstar_ne.1.symm] at hN
  have hF_card : ({w, w', r} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hww'.symm, hwr]), Finset.card_pair hrw']
  have hk : (S.pairsMeeting {w, w', r}).card = 2 := by
    rw [show S.pairsMeeting {w, w', r} = S.pairsMeeting {w', r} from
        Finset.filter_congr fun pr' hpr' => by
          have (hc : pr'.Contains w) := hS.pair_unique hpr' hpr_w hc hpr_w_c ▸ hpr_w_c'
          grind [ZeroPair.Contains],
      card_pairsMeeting_pair hS hpw'.symm hrw' hpr_part ⟨pr, hpr, pr.contains_partner hprp⟩,
      ite_eq_left ⟨pr_w, hpr_w, hpr_w_c'⟩]
  exact step_of_reduction_wt_le hS hred hp_wt (fun _ => 0) (G := 0) (fun u hu hup =>
    Reduction.wt_le hred hS fun x hx hxu => by
      have hu' := (Finset.mem_sdiff.1 hu).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hu' (by simp [hS.isPartner_unique_right hxu.symm hw_part])
      · exact hu' (by simp [hS.isPartner_unique_right hxu.symm hw_part.symm])
      · exact hup (hS.isPartner_unique_right hxu.symm hpr_part))
    (by simp) (by simp [hF_card, hk]) (by simp) (by simp [hF_card, hk])

/-- Case 5a with an explicit successor: eliminating a non-affine gate reading a paired
parameter `p` and another parameter `w` by `S.andOnPairStep` is a valid step with `ΔW ≤ 9 Δa`.
Here `prw` is the pair of `w`, if any, `G` is the constant `c` once `w = b`, `Hr` is a child of
`pr.partner p`, and in the opposite-bias paired case `K` is a gate reading `G` and `Hw'` is a
child of `q.partner w`. -/
theorem Valid.step_andOnPair_of {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hndeg : ¬ S.DegeneratePair) (hnsh : ¬ S.PartnersShareChild) {G : ℕ} (hG : G ∈ S.gates)
    {p w : ℕ} {pr : ZeroPair} (hpr : pr ∈ S.pairs)
    (hprp : pr.Contains p) (hwpar : w ∈ S.params) (hpw : p ≠ w) (hGp : (S.gate G).Reads p)
    (hGw : (S.gate G).Reads w) {prw : Option ZeroPair} (hprw_none : prw = none → ¬ S.Paired w)
    (hprw_some : ∀ q, prw = some q → q ∈ S.pairs ∧ q.Contains w) {b c : Bool}
    (hbc : ∀ val : ℕ → Bool, val w = b → (S.gate G).eval val = c) {Hr : ℕ ⊕ ℕ}
    (hHr : Hr ∈ S.children (pr.partner p)) {K : ℕ} {Hw' : ℕ ⊕ ℕ}
    (hK : ∀ q, prw = some q → b ≠ q.bias w → K ∈ S.gates ∧ (S.gate K).Reads G)
    (hHw' : ∀ q, prw = some q → b ≠ q.bias w → Hw' ∈ S.children (q.partner w)) :
    Step f S (S.andOnPairStep G pr p w prw b c Hr K Hw') := by
  obtain ⟨hrp, hprr, hrpar, hpr_part'⟩ := partner_properties hS hpr hprp
  have hwr : w ≠ pr.partner p := ne_partner_of_reads hS hnsh hpr hprp hG hGp hGw
  have hcpG : S.children p = {.inl G} := Paired.children_eq_singleton hndeg ⟨pr, hpr, hprp⟩
    ((SemiCircuit.inl_mem_children _).2 ⟨hG, hGp⟩)
  have hHr_ne : Hr ≠ .inl G := Valid.child_partner_ne_of_reads hS hnsh hpr hprp hG hGp hHr
  have hred_r := Valid.reduction_fixConst_partner hS hpr hprp
  have hdel_Hr₁ := deletable_fixConst_child hS (S.pairsAvoid (pr.partner p)) (pr.partnerBias p) hHr
  have hw_par₁ : w ∈ (S.fixConst (pr.partner p) (pr.partnerBias p)).params :=
    Finset.mem_erase.2 ⟨hwr, hwpar⟩
  have hS₁G := fixConst_gate_eval_of_not_reads (b := pr.partnerBias p)
    (fun hr => (Gate.eq_or_eq_of_reads hpw hGp hGw hr).elim hrp hwr.symm)
  rcases prw with _ | pr_w
  · have hwp := hprw_none rfl
    dsimp only [andOnPairStep]
    obtain ⟨hred, hp_wt₃⟩ := andOnPair_fix_w_reduction hred_r hG hcpG hHr_ne hdel_Hr₁ hw_par₁ hS₁G
      hbc fun pr' hpr' hcw => absurd ⟨pr', (Finset.mem_filter.1 hpr').1, hcw⟩ hwp
    have hk : (S.pairsMeeting {w, pr.partner p}).card = 1 := by
      rw [card_pairsMeeting_pair hS hpw hwr hpr_part'.symm ⟨pr, hpr, hprr⟩, ite_eq_right hwp]
    have hw_wt : S.wt w = 5 := by
      rw [wt_of_mem (mem_unpaired.2 ⟨hwpar, hwp⟩), deg, config_weight,
        weight_of_one_le (Finset.card_pos.2 ⟨.inl G, (SemiCircuit.inl_mem_children _).2 ⟨hG, hGw⟩⟩)]
    exact step_of_reduction_wt_le hS hred hp_wt₃ (fun _ => 0) (G := 0)
      (fun u _ hup => Reduction.wt_le hred hS fun x hx hxu => (Finset.mem_insert.1 hx).elim
        (fun h => hwp (IsPartner.paired (h ▸ hxu)))
        (fun h => hup (hS.isPartner_unique_right
          (Finset.mem_singleton.1 h ▸ hxu).symm hpr_part'.symm)))
      (by simp) (by simp [Finset.card_pair hwr, hk]) (by simp)
      (by simp [Finset.card_pair hwr, hk, Finset.sum_pair hwr, hw_wt]; omega)
  · obtain ⟨hpr_w, hpr_w_c⟩ := hprw_some pr_w rfl
    obtain ⟨hww', hpr_w_c', hw'_par, hw_part⟩ := partner_properties hS hpr_w hpr_w_c
    obtain ⟨hrw', hpw'⟩ := partner_ne_of_andOnPair hS hpr hpr_w hprp hpr_w_c hpw hwr
    dsimp only [andOnPairStep]
    by_cases hb_eq : b = pr_w.bias w
    · rw [ite_eq_left hb_eq]
      exact step_andOnPair_some_eq hS hpr hprp hpr_w hpr_w_c hG hpw hwr hpr_part'.symm hw_part
        hcpG hHr_ne hb_eq hred_r hdel_Hr₁ hw_par₁ hS₁G hbc
    · rw [ite_eq_right hb_eq]
      exact step_andOnPair_some_ne hS hnsh hpr hprp hpr_w hpr_w_c hG hpw hwr hGp hGw
        hpr_part'.symm hww' hpr_w_c' hrpar hwpar hw'_par hw_part hrw' hpw' hcpG hHr hHr_ne
        (hK pr_w rfl hb_eq).1 (hK pr_w rfl hb_eq).2 (hHw' pr_w rfl hb_eq)
        hred_r hdel_Hr₁ hw_par₁ hS₁G hbc

/-- Eliminating a non-affine gate reading a paired parameter `p` and another parameter `w` gives a
valid step with `ΔW ≤ 9 Δa`. -/
theorem Valid.step_of_andOnPair {S : State n} {f : BooleanFunction n} {d : ℕ} (hS : S.Valid f)
    (hf : IsAffineDisperser f d) (ha : d < S.a) (hndel : ¬ S.DeletionAvailable)
    (hndeg : ¬ S.DegeneratePair) (hnsh : ¬ S.PartnersShareChild) (hand : S.AndOnPair) :
    ∃ S', Step f S S' := by
  obtain ⟨G, hG, hnotaff, p, w, ⟨pr, hpr, hprp⟩, hwpar, hpw, hGp, hGw⟩ := hand
  obtain ⟨b, c, hbc⟩ := Gate.exists_const_of_not_isAffineOp hnotaff (Gate.args_of_reads hpw hGp hGw)
  obtain ⟨Hr, hHr⟩ :=
    Finset.card_eq_one.1 (Paired.deg_eq_one hndeg ⟨pr, hpr, pr.contains_partner hprp⟩)
  have hHr_mem : Hr ∈ S.children (pr.partner p) := hHr ▸ Finset.mem_singleton_self _
  obtain ⟨K, hK, hKr⟩ : ∃ K ∈ S.gates, (S.gate K).Reads G := by
    by_contra! hno
    exact hndel <| Or.inr <| Or.inl ⟨G, hG, hno, fun hread =>
      Valid.false_of_fix hS hf ha hwpar b ∅ (Finset.empty_subset _) (Finset.notMem_empty _)
        (c ^^ S.out.neg) fun val hcons _ hfix => by
          simp only [Lit.eval, show S.out.arg = .node G from hread, Arg.eval_node,
            hcons.2 G hG, hbc val (by simpa using hfix)]⟩
  by_cases hwp : S.Paired w
  · obtain ⟨q, hq, hqw⟩ := hwp
    obtain ⟨Hw', hHw'⟩ :=
      Finset.card_eq_one.1 (Paired.deg_eq_one hndeg ⟨q, hq, q.contains_partner hqw⟩)
    exact ⟨_, Valid.step_andOnPair_of hS hndeg hnsh hG hpr hprp hwpar hpw hGp hGw (prw := some q)
      nofun (fun _ h => Option.some.inj h ▸ ⟨hq, hqw⟩) hbc hHr_mem (K := K) (Hw' := Hw')
      (fun _ _ _ => ⟨hK, hKr⟩)
      (fun _ h _ => Option.some.inj h ▸ hHw' ▸ Finset.mem_singleton_self _)⟩
  · exact ⟨_, Valid.step_andOnPair_of hS hndeg hnsh hG hpr hprp hwpar hpw hGp hGw (prw := none)
      (fun _ => hwp) nofun hbc hHr_mem (K := K) (Hw' := Hr) nofun nofun⟩

/-! ### Normal form -/

/-- A normal state has no movable affine gate and satisfies none of Cases 1–5a. -/
structure Normal (S : State n) : Prop where
  not_movable : ¬ S.Movable
  no_deletion : ¬ S.DeletionAvailable
  no_deg_pair : ¬ S.DegeneratePair
  no_shared_child : ¬ S.PartnersShareChild
  no_pair_system : ¬ S.PairInSystem
  no_and_pair : ¬ S.AndOnPair

/-- Every parameter occurring in an affine equation of a normal state is unpaired with degree at
least `2`. -/
theorem Normal.unpaired_of_mem_terms {S : State n} (hN : S.Normal) {e x : ℕ} (he : e ∈ S.eqns)
    (hx : x ∈ (S.eqn e).terms) (hxpar : x ∈ S.params) :
    x ∈ S.unpaired ∧ 2 ≤ S.deg x := by
  have hxunp : x ∈ S.unpaired :=
    mem_unpaired.2 ⟨hxpar, fun hp => hN.no_pair_system ⟨x, hp, e, he, hx⟩⟩
  refine ⟨hxunp, Nat.le_of_not_lt fun hlt => hN.no_deletion (Or.inr (Or.inr (Or.inr
    ⟨x, hxunp, e, children_eq_singleton (by omega)
      ((SemiCircuit.inr_mem_children _).2 ⟨he, hx⟩)⟩)))⟩

/-- Any parameter read by a non-affine gate of a normal state is unpaired with degree at least
`1`. -/
theorem Normal.unpaired_of_and_reads {S : State n} (hN : S.Normal) {G p w : ℕ}
    (hG : G ∈ S.gates) (hnotaff : ¬ IsAffineOp (S.gate G).op)
    (hpw : p ≠ w) (hp_par : p ∈ S.params) (hw_par : w ∈ S.params)
    (hGp : (S.gate G).Reads p) (hGw : (S.gate G).Reads w) :
    p ∈ S.unpaired ∧ 1 ≤ S.deg p :=
  ⟨mem_unpaired.2 ⟨hp_par, fun hp =>
      hN.no_and_pair ⟨G, hG, hnotaff, p, w, hp, hw_par, hpw, hGp, hGw⟩⟩,
    Finset.card_pos.2 ⟨.inl G, (SemiCircuit.inl_mem_children _).2 ⟨hG, hGp⟩⟩⟩

/-- In a normal state, every gate reads two distinct inputs. -/
theorem Normal.two_reads_of_gate {S : State n} (hN : S.Normal) {G : ℕ} (hG : G ∈ S.gates) :
    ∃ a b, a ≠ b ∧ (S.gate G).Reads a ∧ (S.gate G).Reads b := by
  have hndeg : ¬ (S.gate G).Degenerate := fun hd =>
    hN.no_deletion (Or.inl ⟨G, hG, (S.gate G).lit,
      fun _ => Gate.reads_of_lit_reads, fun val _ _ => Gate.eval_lit hd val⟩)
  match hgl : (S.gate G).left, hgr : (S.gate G).right with
  | .const c, _ => exact absurd (Or.inl ⟨c, hgl⟩) hndeg
  | _, .const c => exact absurd (Or.inr (Or.inl ⟨c, hgr⟩)) hndeg
  | .node a, .node b =>
    exact ⟨a, b, fun he => hndeg (Or.inr (Or.inr (by rw [hgl, hgr, he]))), Or.inl hgl, Or.inr hgr⟩

/-- Either Cases 1–5a yield a valid step strictly reducing `m + s` with `ΔW ≤ 9 Δa`, or `S` is in
normal form. -/
theorem Valid.step_or_normal {S : State n} {f : BooleanFunction n} {d : ℕ} (hS : S.Valid f)
    (hf : IsAffineDisperser f d) (ha : d < S.a) (hnmov : ¬ S.Movable) :
    (∃ S', Step f S S') ∨ S.Normal := by
  classical
  exact if hdel : S.DeletionAvailable then .inl (Valid.step_of_deletion hS hf ha hdel)
    else if hdeg : S.DegeneratePair then .inl (Valid.step_of_degeneratePair hS hdeg)
    else if hsh : S.PartnersShareChild then
      .inl (Valid.step_of_partnersShareChild hS hdel hdeg hsh)
    else if hsys : S.PairInSystem then .inl (Valid.step_of_pairInSystem hS hf ha hdeg hsh hsys)
    else if hand : S.AndOnPair then .inl (Valid.step_of_andOnPair hS hf ha hdel hdeg hsh hand)
    else .inr ⟨hnmov, hdel, hdeg, hsh, hsys, hand⟩

end State

end Cslib.Circuits.Boolean.AffineDisperser4n
