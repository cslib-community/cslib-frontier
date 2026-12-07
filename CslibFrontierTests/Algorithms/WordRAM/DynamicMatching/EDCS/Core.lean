/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core

/-!
# Tests for EDCS Core module

Concrete boundary witnesses exercising the combinatorial EDCS approximation and sparsity bounds,
the `3/2` extremal sharpness family, `balancedParams`, truncated Hopcroft–Karp, lazy epoch
preservation, and the Word-RAM initialization / edge-pool execution certificates (`initSetupCode`,
`allocAndLinkGCode`, `unlinkAndFreeGCode`).
-/

namespace CslibFrontierTests.Algorithms.WordRAM.DynamicMatching.EDCS.Core

open Cslib.WordRAM
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM
open Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

public section

/-! ### Combinatorial EDCS Witnesses -/

/-- On the `k = 1` extremal `3 × 3` graph, `extremalSubgraph 1` is a `(3, 2)`-EDCS with
`μ(G) = 3`, `μ(H) = 2`, satisfying the exact `3/2` approximation inequality and König sparsity
bound `|E(H)| ≤ 3 * μ(G)`. -/
theorem extremal_one_witness :
    IsEDCS (extremalGraph 1) (extremalSubgraph 1) 3 2 ∧
    (∃ M_G, IsMaxMatching (extremalGraph 1) M_G ∧ M_G.card = 3) ∧
    (∃ M_H, IsMaxMatching (extremalSubgraph 1) M_H ∧ M_H.card = 2) ∧
    (edgeSet (extremalSubgraph 1)).card ≤ 9 := by
  obtain ⟨hEDCS, ⟨M_G, hMG, hcardG⟩, ⟨M_H, hMH, hcardH⟩⟩ := edcs_extremal_three_half_tight 1
  have happrox := edcs_matching_approx hEDCS (by decide : 2 ≤ 3) hMH hMG.1
  have hcard : (edgeSet (extremalSubgraph 1)).card ≤ 3 * M_G.card := edcs_card_le hEDCS hMG
  have _ : 2 * 2 * 3 ≤ (2 * 3 + 2) * 2 := by simp [hcardG, hcardH] at happrox ⊢
  exact ⟨hEDCS, ⟨M_G, hMG, hcardG⟩, ⟨M_H, hMH, hcardH⟩, by omega⟩

/-- Degenerate `k = 0` boundary of the extremal family has empty matchings `μ(G) = μ(H) = 0`. -/
theorem extremal_zero_witness :
    IsEDCS (extremalGraph 0) (extremalSubgraph 0) 1 0 ∧
    (∃ M_G, IsMaxMatching (extremalGraph 0) M_G ∧ M_G.card = 0) := by
  obtain ⟨hEDCS, hG, _⟩ := edcs_extremal_three_half_tight 0
  exact ⟨hEDCS, hG⟩

/-- Concrete `balancedParams` regime (`nL = nR = 16`, `invEps = 2`, `√16 = 4 ≥ 2`) gives the
`(3/2 + 1/2) = 2`-approximation ratio and satisfies the `O(invEps² √n)` charge bound. -/
theorem balancedParams_witness :
    let P := balancedParams 16 16 64 2 (by decide)
    1 ≤ P.betaLo ∧ P.betaLo ≤ P.beta ∧ 1 ≤ P.deltaGap ∧
    P.insertCharge ≤ 6000000 * 2 ^ 2 * Nat.sqrt 16 ∧
    P.deleteCharge ≤ 6000000 * 2 ^ 2 * Nat.sqrt 16 ∧
    (∀ mCard optCard, P.approxNum * optCard ≤ P.approxDen * mCard →
      4 * optCard ≤ 8 * mCard) := by
  intro P
  obtain ⟨hins, hdel⟩ := balancedParams_charge_le (nL := 16) (nR := 16) (maxEdges := 64)
    (invEps := 2) (by decide) (Nat.le_sqrt.mpr (by decide))
  exact ⟨P.betaLo_pos, P.betaLo_le_beta, P.deltaGap_pos, hins, hdel,
    fun _ _ h => balancedParams_approx (nL := 16) (nR := 16) (maxEdges := 64) (invEps := 2)
      (by decide) h⟩

/-! ### Truncated Hopcroft–Karp & Lazy Epoch Witnesses -/

/-- Running `K = 2` phases of truncated Hopcroft–Karp on a `3 × 3` matching graph produces a
matching `M₀` with `2 * |M'| ≤ 3 * |M₀|` for every matching `M'` (forcing `|M₀| ≥ 2`). -/
theorem truncated_hk_witness :
    let G : Fin 3 × Fin 3 → Bool := fun p => decide (p.1 = p.2)
    let adj : Fin 3 → List (Fin 3) := fun u => [u]
    let res := hkLoop G adj 2 0 (Vector.replicate 3 none)
    IsMatching G (mateMatching res.mate) ∧ 2 ≤ (mateMatching res.mate).card := by
  intro G adj res
  have hadj : BipAdjValid G adj := by
    intro u v
    simp [G, adj, eq_comm]
  obtain ⟨hM, hbound⟩ := truncated_hk_approx hadj 2
  let M3 : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}
  have hM3 : IsMatching G M3 := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      fin_cases e <;> simp [M3, G] at he ⊢
    · intro u v₁ v₂ h₁ h₂
      fin_cases u <;> fin_cases v₁ <;> fin_cases v₂ <;> simp [M3] at h₁ h₂ ⊢
    · intro u₁ u₂ v h₁ h₂
      fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v <;> simp [M3] at h₁ h₂ ⊢
  have hcard3 : M3.card = 3 := by decide
  have hle : 2 * M3.card ≤ 3 * (mateMatching res.mate).card := hbound M3 hM3
  rw [hcard3] at hle
  exact ⟨hM, by omega⟩

/-- Concrete lazy-epoch witness: starting from a `3/2`-approximate matching `M₀` of size `4` on
`G₀` and applying `d = 1` edge insertion/deletion with `epochR = 4` preserves
`6 * |M'| ≤ 14 * |M_curr|`. -/
theorem epoch_approx_witness :
    let G₀ : Fin 4 × Fin 4 → Bool := fun p => decide (p.1 = p.2)
    let M_curr : Finset (Fin 4 × Fin 4) := {(0, 0), (1, 1), (2, 2)}
    ∀ M' : Finset (Fin 4 × Fin 4), IsMatching G₀ M' →
      2 * (4 - 1) * M'.card ≤ (4 * 3 + 2) * M_curr.card := by
  intro G₀ M_curr M' hM'
  let M₀ : Finset (Fin 4 × Fin 4) := {(0, 0), (1, 1), (2, 2), (3, 3)}
  have hM0_card : M₀.card = 4 := by decide
  have hMc_card : M_curr.card = 3 := by decide
  have hEp0 : ∀ M'' : Finset (Fin 4 × Fin 4), IsMatching G₀ M'' → 2 * M''.card ≤ 3 * M₀.card := by
    intro M'' hM''
    have hsub : M'' ⊆ M₀ := by
      intro ⟨u, v⟩ hmem
      have hG := hM''.1 (u, v) hmem
      fin_cases u <;> fin_cases v <;> simp [G₀, M₀] at hG ⊢
    have hle := Finset.card_le_card hsub
    omega
  exact epoch_approx_preserved (G₀ := G₀) (G_curr := G₀) (M₀ := M₀) (M_curr := M_curr)
    (A := 2) (B := 3) (epochR := 4) (d := 1) (by decide) (by omega) (by omega)
    (by simp) hEp0 hM'

/-! ### Word-RAM Initialization and Edge-Pool Execution Witnesses -/

/-- Concrete small parameter bundle (`2 × 2`, capacity `4`) for Word-RAM round-trip tests. -/
abbrev smallParams : Params where
  nL := 2
  nR := 2
  maxEdges := 4
  beta := 4
  betaScan := 3
  gamma := 1
  phasesK := 1
  epochR := 2
  hBetaScan := by decide
  hBeta := by decide
  hGamma := by decide
  hK := by decide
  hR := by decide

private theorem init_smallParams_rep :
    ∃ y₀ : Data 48,
      Rep smallParams 64 0 (initState smallParams) y₀ ∧
      IsEDCS (memGraph smallParams 0 y₀.mem) (memH smallParams 0 y₀.mem) 4 1 ∧
      (edgeSet (memH smallParams 0 y₀.mem)).card = 0 ∧
      (memMatching smallParams 0 y₀.mem).card = 0 ∧
      y₀.mem (0 + sNumG) = 0 := by
  have hw : Fits 64 (smallParams.wordBound 0) := by
    change smallParams.wordBound 0 < 2 ^ 64
    decide
  let x₀ : Data 48 :=
    { regs := fun i =>
        if h : i.val < 8 then encodeParams smallParams ⟨i.val, h⟩
        else if i = rBase then 0
        else if i = rFrontier then smallParams.space
        else 0
      mem := fun _ => 0 }
  have hbdd : x₀.Bounded 64 := by
    refine ⟨?_, fun _ => by change 0 < 2 ^ 64; decide⟩
    intro i
    change x₀.regs i < 2 ^ 64
    fin_cases i <;> decide
  have hpar : ∀ j : Fin 8, x₀.regs (initParamMap j) = encodeParams smallParams j := by
    intro j
    fin_cases j <;> rfl
  obtain ⟨y₀, _, _, hrep₀, _, _⟩ := exec_initSetupCode (P := smallParams) (w := 64) (base := 0)
    hw hbdd rfl rfl hpar (fun _ _ => rfl)
  have hal0 : ∀ h' : Fin smallParams.maxEdges, y₀.mem (aAlive smallParams 0 + h'.val) = 0 := by
    intro h'
    rcases hrep₀.quiescent.pool.alive_bool h' with h0 | h1
    · exact h0
    · exfalso
      have hhe := congrFun hrep₀.handle_eq h'
      simp only [initState, memHandleEdge, h1, ↓reduceIte] at hhe
      have ⟨hu, hv⟩ := hrep₀.quiescent.pool.ends_lt h' h1
      simp only [hu, hv, ↓reduceDIte] at hhe
      cases hhe
  have hinH0 : ∀ h' : Fin smallParams.maxEdges, y₀.mem (aInH smallParams 0 + h'.val) = 0 := by
    intro h'
    rcases hrep₀.quiescent.sub.inH_bool h' with h0 | h1
    · exact h0
    · exfalso
      have := (hal0 h').symm.trans (hrep₀.quiescent.sub.inH_alive h' h1)
      omega
  refine ⟨y₀, hrep₀, hrep₀.quiescent.isEDCS, ?_, ?_, ?_⟩
  · rw [SubgraphInv.card_memH_eq hrep₀.quiescent.pool hrep₀.quiescent.sub,
      hrep₀.quiescent.sub.numH_eq]
    simp [hinH0]
  · rw [← hrep₀.matching_eq]
    rfl
  · rw [hrep₀.quiescent.pool.numG_eq]
    simp [hal0]

/-- Concrete Word-RAM edge insertion and deletion round-trip on `smallParams` (`w = 64`,
`base = 0`): starting from the `initSetupCode` state, `allocAndLinkGCode` inserts `(0, 1)`
(setting `memGraph (0, 1) = true` and `sNumG = 1`), and `unlinkAndFreeGCode` removes it
(restoring `memGraph (0, 1) = false` and `sNumG = 0`). -/
theorem wordRAM_insert_delete_roundtrip :
    ∃ (y₀ y₁ y₂ : Data 48),
      Rep smallParams 64 0 (initState smallParams) y₀ ∧
      ExecWithin 64 allocAndLinkGCode
        ((((y₀.set rZero 0).set rOne 1).set rU 0).set rV 1) y₁ 125 ∧
      memGraph smallParams 0 y₁.mem (⟨0, by decide⟩, ⟨1, by decide⟩) = true ∧
      y₁.mem (0 + sNumG) = 1 ∧
      ExecWithin 64 unlinkAndFreeGCode y₁ y₂ 105 ∧
      memGraph smallParams 0 y₂.mem (⟨0, by decide⟩, ⟨1, by decide⟩) = false ∧
      y₂.mem (0 + sNumG) = 0 := by
  have hw : Fits 64 (smallParams.wordBound 0) := by
    change smallParams.wordBound 0 < 2 ^ 64
    decide
  obtain ⟨y₀, hrep₀, _, _, _, hng₀⟩ := init_smallParams_rep
  let x₁ : Data 48 := (((y₀.set rZero 0).set rOne 1).set rU 0).set rV 1
  have hnotG : memGraph smallParams 0 x₁.mem (⟨0, by decide⟩, ⟨1, by decide⟩) = false := by
    change memGraph smallParams 0 y₀.mem _ = false
    rw [← hrep₀.graph_eq]
    rfl
  have hfree : ∃ h₀ : Fin smallParams.maxEdges, x₁.mem (aAlive smallParams 0 + h₀.val) = 0 := by
    refine ⟨⟨0, by decide⟩, ?_⟩
    rcases hrep₀.quiescent.pool.alive_bool ⟨0, by decide⟩ with h0 | h1
    · exact h0
    · exfalso
      have hhe := congrFun hrep₀.handle_eq ⟨0, by decide⟩
      have ⟨hu, hv⟩ := hrep₀.quiescent.pool.ends_lt ⟨0, by decide⟩ h1
      simp only [initState, memHandleEdge, h1, hu, hv, ↓reduceIte, ↓reduceDIte] at hhe
      cases hhe
  have hb₀ : x₁.regs rBase = 0 := by
    simp [x₁, Data.set, hrep₀.base_eq, rBase, rZero, rOne, rU, rV]
  obtain ⟨y₁, h, he₁, hb₁, rh₁, hu₁, hv₁, h0₁, h1₁, _, hhdr₁, hp₁, hsub₁, hm₁, hhe₁, hgr₁, hmt₁,
      hinH₁, hng₁, _, _, _⟩ :=
    exec_allocAndLinkGCode (P := smallParams) (w := 64) (base := 0) (u := ⟨0, by decide⟩)
      (v := ⟨1, by decide⟩) hw hb₀
      (by simp [x₁, Data.set, rZero, rOne, rU, rV])
      (by simp [x₁, Data.set, rOne, rU, rV])
      (by simp [x₁, Data.set, rU, rV])
      (by simp [x₁, Data.set])
      hrep₀.quiescent.hdr hrep₀.quiescent.pool hrep₀.quiescent.sub hrep₀.quiescent.matchInv
      hnotG hfree
  have hhe₁_h : memHandleEdge smallParams 0 y₁.mem h = some (⟨0, by decide⟩, ⟨1, by decide⟩) := by
    rw [hhe₁, Function.update_self]
  have hal₁ : y₁.mem (aAlive smallParams 0 + h.val) = 1 := by
    rcases hp₁.alive_bool h with h0 | h1
    · exfalso
      simp [memHandleEdge, h0] at hhe₁_h
    · exact h1
  have ⟨hu_lt, hv_lt⟩ := hp₁.ends_lt h hal₁
  have hpair : y₁.mem (aUEnd smallParams 0 + h.val) = 0 ∧
      y₁.mem (aVEnd smallParams 0 + h.val) = 1 := by
    simp only [memHandleEdge, hal₁, hu_lt, hv_lt, ↓reduceIte, ↓reduceDIte, Option.some.injEq,
      Prod.mk.injEq, Fin.ext_iff] at hhe₁_h
    exact hhe₁_h
  have hinM₁ : y₁.mem (aInM smallParams 0 + h.val) = 0 := by
    rcases hm₁.inM_bool h with h0 | h1
    · exact h0
    · exfalso
      have hmem : (⟨0, by decide⟩, ⟨1, by decide⟩) ∈ memMatching smallParams 0 y₁.mem := by
        simp only [memMatching, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hm₁.matchL_iff ⟨0, by decide⟩ ⟨1, by decide⟩).mpr ⟨h, h1, hpair.1, hpair.2⟩
      rw [hmt₁, show x₁.mem = y₀.mem from rfl, ← hrep₀.matching_eq] at hmem
      simp [initState] at hmem
  obtain ⟨y₂, he₂, _, _, _, _, _, _, _, _, hgr₂, _, hng₂, _, _, _⟩ :=
    exec_unlinkAndFreeGCode (P := smallParams) (w := 64) (base := 0)
      (h := h) (u := ⟨0, by decide⟩) (v := ⟨1, by decide⟩)
      hw hb₁ h0₁ h1₁ rh₁ hu₁ hv₁ hhdr₁ hp₁ hsub₁ hm₁ hal₁ hpair.1 hpair.2 hinH₁ hinM₁
  exact ⟨y₀, y₁, y₂, hrep₀, he₁, by rw [hgr₁, Function.update_self],
    by rw [hng₁, show x₁.mem = y₀.mem from rfl, hng₀], he₂,
    by rw [hgr₂, Function.update_self], by rw [hng₂, hng₁, show x₁.mem = y₀.mem from rfl, hng₀]⟩

end

end CslibFrontierTests.Algorithms.WordRAM.DynamicMatching.EDCS.Core
