/-
Copyright (c) 2026 Samuel Schlesinger, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Davide Paglieri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Logics.Propositional.Resolution.FusionInterpolation
import CslibFrontier.Logics.Propositional.Resolution.GraphIsomorphism
import CslibFrontier.Logics.Propositional.Resolution.OrderingPrincipleWidth
import CslibFrontier.Logics.Propositional.Resolution.PyramidOrPebbling

/-! # Tests for Resolution on graph isomorphism, fusion, OR-pebbling, and `minTreeSize` -/

set_option linter.privateModule false

/-! ## Logics/Propositional/Resolution/GraphIsomorphism.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Resolution.GraphIsomorphism

open Cslib.Logic.PL CNF SimpleGraph

/-! ### Concrete small-`n` witnesses (`K_3 ≃g K_3` and `K_3` vs `P_3`) -/

/-- `K_3 ≃g K_3` produces a satisfiable graph isomorphism CNF with axiom width at most `3`. -/
example :
    let trivialColor : Fin 3 → Unit := fun _ => ()
    (coloredIsoCNF (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3))
      trivialColor trivialColor).Satisfiable ∧
      ∀ cl ∈ coloredIsoCNF (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3))
        trivialColor trivialColor, cl.width ≤ 3 := by
  intro trivialColor
  refine ⟨satisfiable_coloredIsoCNF_iff.2 ⟨SimpleGraph.Iso.refl, fun _ => rfl⟩, fun cl hcl => ?_⟩
  have hcol : ∀ c : Unit, (Finset.univ.filter fun x : Fin 3 => trivialColor x = c).card ≤ 3 := by
    intro _
    exact (Finset.card_filter_le _ _).trans (by simp)
  exact (width_le_of_mem_coloredIsoCNF hcol hcol hcl).trans (by decide)

private def pathThree : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm.symm _ _ h := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  loopless.irrefl u h := by fin_cases u <;> simp at h

private instance : DecidableRel pathThree.Adj := fun u v =>
  inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

private def trivialColor : Fin 3 → Unit := fun _ => ()

private noncomputable def k3p3CNF : CNF (Fin 3 × Fin 3) :=
  coloredIsoCNF (⊤ : SimpleGraph (Fin 3)) pathThree trivialColor trivialColor

private lemma k3p3_width_le_of_sub {c : Clause (Fin 3 × Fin 3)}
    {S : Finset (Literal (Fin 3 × Fin 3))} (hsub : ∀ l ∈ c, l ∈ S) (hS : S.card ≤ 3) :
    c.width ≤ 3 :=
  (Finset.card_le_card fun l hl => hsub l (List.mem_toFinset.1 hl)).trans hS

private lemma k3p3_mem_tot (v : Fin 3) :
    coloredIsoTotalityClause trivialColor trivialColor v ∈ k3p3CNF :=
  mem_coloredIsoCNF.2 (.inl ⟨v, rfl⟩)

private lemma k3p3_mem_inj {v₁ v₂ w : Fin 3} (h : v₁ ≠ v₂) :
    coloredIsoPairClause v₁ w v₂ w ∈ k3p3CNF :=
  mem_coloredIsoCNF.2 (.inr (.inr (.inr (.inl ⟨w, v₁, v₂, rfl, rfl, h, rfl⟩))))

private lemma k3p3_mem_nadj {v₁ v₂ : Fin 3} (hv : v₁ ≠ v₂) {w₁ w₂ : Fin 3}
    (hw : ¬ pathThree.Adj w₁ w₂) : coloredIsoPairClause v₁ w₁ v₂ w₂ ∈ k3p3CNF :=
  mem_coloredIsoCNF.2 (.inr (.inr (.inr (.inr ⟨v₁, w₁, v₂, w₂, rfl, rfl,
    fun hiff => hw (hiff.1 hv), rfl⟩))))

private lemma k3p3_step_force {u v w w' : Fin 3} (huv : u ≠ v)
    (hw : w = 0 ∨ w = 2) (hw' : w' = 0 ∨ w' = 2) (hww' : w ≠ w') :
    ∃ ls, k3p3CNF.IsProof ls ∧
      (∃ c ∈ ls, (∀ l ∈ c, l = ((u, w), false) ∨ l = ((v, 1), true)) ∧ ((v, 1), true) ∈ c) ∧
      ∀ c ∈ ls, c.width ≤ 3 := by
  have hnadj : ¬ pathThree.Adj w w' := by
    rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl <;> simp_all [pathThree]
  have hcol3 : ∀ c : Unit, (Finset.univ.filter fun x : Fin 3 => trivialColor x = c).card ≤ 3 :=
    fun _ => (Finset.card_filter_le _ _).trans (by simp)
  let cT := coloredIsoTotalityClause trivialColor trivialColor v
  let cA := coloredIsoPairClause u w v w
  let cB := coloredIsoPairClause u w v w'
  let r₁ := cT.resolvent cA (v, w)
  let r₂ := r₁.resolvent cB (v, w')
  have hT : cT ∈ k3p3CNF := k3p3_mem_tot v
  have hA : cA ∈ k3p3CNF := k3p3_mem_inj huv
  have hB : cB ∈ k3p3CNF := k3p3_mem_nadj huv hnadj
  have hv_w : ((v, w), true) ∈ cT := mem_coloredIsoTotalityClause.2 ⟨w, rfl, rfl⟩
  have hv_w' : ((v, w'), true) ∈ cT := mem_coloredIsoTotalityClause.2 ⟨w', rfl, rfl⟩
  have hv_1 : ((v, 1), true) ∈ cT := mem_coloredIsoTotalityClause.2 ⟨1, rfl, rfl⟩
  have hr₁_w' : ((v, w'), true) ∈ r₁ :=
    Clause.mem_resolvent.2 (Or.inl ⟨hv_w', by simp [hww'.symm]⟩)
  have hr₁_1 : ((v, 1), true) ∈ r₁ :=
    Clause.mem_resolvent.2 (Or.inl ⟨hv_1, by rcases hw with rfl | rfl <;> simp⟩)
  have hr₂_1 : ((v, 1), true) ∈ r₂ :=
    Clause.mem_resolvent.2 (Or.inl ⟨hr₁_1, by rcases hw' with rfl | rfl <;> simp⟩)
  have hr₁_sub : ∀ l ∈ r₁,
      l ∈ ({((u, w), false), ((v, 1), true), ((v, w'), true)} : Finset _) := by
    intro l hl
    rcases Clause.mem_resolvent.1 hl with ⟨hlT, hne⟩ | ⟨hlA, hne⟩
    · obtain ⟨z, -, rfl⟩ := mem_coloredIsoTotalityClause.1 hlT
      have hz : z = 1 ∨ z = w' := by
        rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl <;> fin_cases z <;> simp_all
      rcases hz with rfl | rfl <;> simp
    · simp only [cA, coloredIsoPairClause, List.mem_cons, List.not_mem_nil, or_false] at hlA
      rcases hlA with rfl | rfl
      · simp
      · exact absurd rfl hne
  have hr₂_sub : ∀ l ∈ r₂, l = ((u, w), false) ∨ l = ((v, 1), true) := by
    intro l hl
    rcases Clause.mem_resolvent.1 hl with ⟨hl1, hne⟩ | ⟨hlB, hne⟩
    · have hmem := hr₁_sub l hl1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hne
    · simp only [cB, coloredIsoPairClause, List.mem_cons, List.not_mem_nil, or_false] at hlB
      rcases hlB with rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl hne
  have hp : k3p3CNF.IsProof [r₂, r₁, cB, cA, cT] := by
    have h1 : k3p3CNF.IsProof [cB, cA, cT] := ((IsProof.nil.mem hT).mem hA).mem hB
    have h2 : k3p3CNF.IsProof [r₁, cB, cA, cT] :=
      h1.resolvent (v, w) (by simp) (by simp) hv_w (by simp [cA, coloredIsoPairClause])
    exact h2.resolvent (v, w') (by simp) (by simp) hr₁_w' (by simp [cB, coloredIsoPairClause])
  refine ⟨[r₂, r₁, cB, cA, cT], hp, ⟨r₂, by simp, hr₂_sub, hr₂_1⟩, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact k3p3_width_le_of_sub (S := {((u, w), false), ((v, 1), true)})
      (fun l hl => by rcases hr₂_sub l hl with rfl | rfl <;> simp)
      (Finset.card_le_two.trans (by decide))
  · exact k3p3_width_le_of_sub hr₁_sub
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
  · exact (width_coloredIsoPairClause_le ..).trans (by decide)
  · exact (width_coloredIsoPairClause_le ..).trans (by decide)
  · exact (width_le_of_mem_coloredIsoCNF hcol3 hcol3 hT).trans (by decide)

private lemma k3p3_derive_neg_end {u v₁ v₂ w w' : Fin 3} (huv₁ : u ≠ v₁) (huv₂ : u ≠ v₂)
    (hv₁₂ : v₁ ≠ v₂) (hw : w = 0 ∨ w = 2) (hw' : w' = 0 ∨ w' = 2) (hww' : w ≠ w') :
    ∃ ls, k3p3CNF.IsProof ls ∧ (∃ c ∈ ls, ∀ l ∈ c, l = ((u, w), false)) ∧
      ∀ c ∈ ls, c.width ≤ 3 := by
  obtain ⟨ls₁, hp₁, ⟨c₁, hc₁, hc₁_sub, hc₁_1⟩, hw₁⟩ := k3p3_step_force huv₁ hw hw' hww'
  obtain ⟨ls₂, hp₂, ⟨c₂, hc₂, hc₂_sub, hc₂_1⟩, hw₂⟩ := k3p3_step_force huv₂ hw hw' hww'
  let cI : Clause (Fin 3 × Fin 3) := coloredIsoPairClause v₁ (1 : Fin 3) v₂ (1 : Fin 3)
  let r₃ := c₁.resolvent cI (v₁, 1)
  let r₄ := c₂.resolvent r₃ (v₂, 1)
  have hr₃_sub : ∀ l ∈ r₃, l = ((u, w), false) ∨ l = ((v₂, 1), false) := by
    intro l hl
    rcases Clause.mem_resolvent.1 hl with ⟨hl1, hne⟩ | ⟨hlI, hne⟩
    · rcases hc₁_sub l hl1 with rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl hne
    · simp only [cI, coloredIsoPairClause, List.mem_cons, List.not_mem_nil, or_false] at hlI
      rcases hlI with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inr rfl
  have hr₃_2 : ((v₂, 1), false) ∈ r₃ :=
    Clause.mem_resolvent.2 (Or.inr ⟨by simp [cI, coloredIsoPairClause], by simp [hv₁₂.symm]⟩)
  have hr₄_sub : ∀ l ∈ r₄, l = ((u, w), false) := by
    intro l hl
    rcases Clause.mem_resolvent.1 hl with ⟨hl2, hne⟩ | ⟨hl3, hne⟩
    · rcases hc₂_sub l hl2 with rfl | rfl
      · rfl
      · exact absurd rfl hne
    · rcases hr₃_sub l hl3 with rfl | rfl
      · rfl
      · exact absurd rfl hne
  have hbase : k3p3CNF.IsProof (cI :: (ls₁ ++ ls₂)) := (hp₁.append hp₂).mem (k3p3_mem_inj hv₁₂)
  have hp₃ : k3p3CNF.IsProof (r₃ :: cI :: (ls₁ ++ ls₂)) :=
    hbase.resolvent (v₁, 1) (List.mem_cons_of_mem _ (List.mem_append_left _ hc₁))
      List.mem_cons_self hc₁_1 (by simp [cI, coloredIsoPairClause])
  have hp₄ : k3p3CNF.IsProof (r₄ :: r₃ :: cI :: (ls₁ ++ ls₂)) :=
    hp₃.resolvent (v₂, 1)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hc₂)))
      List.mem_cons_self hc₂_1 hr₃_2
  refine ⟨r₄ :: r₃ :: cI :: (ls₁ ++ ls₂), hp₄, ⟨r₄, List.mem_cons_self, hr₄_sub⟩, fun c hc => ?_⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · exact k3p3_width_le_of_sub (S := {((u, w), false)}) (fun l hl => by simp [hr₄_sub l hl])
      (by simp)
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact k3p3_width_le_of_sub (S := {((u, w), false), ((v₂, 1), false)})
        (fun l hl => by rcases hr₃_sub l hl with rfl | rfl <;> simp)
        (Finset.card_le_two.trans (by decide))
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact (width_coloredIsoPairClause_le ..).trans (by decide)
      · exact (List.mem_append.1 hc).elim (hw₁ c) (hw₂ c)

private lemma k3p3_derive_pos_mid {u v₁ v₂ : Fin 3} (huv₁ : u ≠ v₁) (huv₂ : u ≠ v₂)
    (hv₁₂ : v₁ ≠ v₂) :
    k3p3CNF.RefutableInWidth 3 ∨
      ∃ ls, k3p3CNF.IsProof ls ∧ (∃ c ∈ ls, ∀ l ∈ c, l = ((u, 1), true)) ∧
        ∀ c ∈ ls, c.width ≤ 3 := by
  have hcol3 : ∀ c : Unit, (Finset.univ.filter fun x : Fin 3 => trivialColor x = c).card ≤ 3 :=
    fun _ => (Finset.card_filter_le _ _).trans (by simp)
  obtain ⟨ls₀, hp₀, ⟨c₀, hc₀, hc₀_sub⟩, hw₀⟩ :=
    k3p3_derive_neg_end huv₁ huv₂ hv₁₂ (.inl rfl) (.inr rfl) (by decide)
  obtain ⟨ls₂, hp₂, ⟨c₂, hc₂, hc₂_sub⟩, hw₂⟩ :=
    k3p3_derive_neg_end huv₁ huv₂ hv₁₂ (.inr rfl) (.inl rfl) (by decide)
  by_cases h0 : ((u, 0), false) ∈ c₀
  · by_cases h2 : ((u, 2), false) ∈ c₂
    · let cT := coloredIsoTotalityClause trivialColor trivialColor u
      have hT : cT ∈ k3p3CNF := k3p3_mem_tot u
      let r₁ := cT.resolvent c₀ (u, 0)
      let r₂ := r₁.resolvent c₂ (u, 2)
      have hu_0 : ((u, 0), true) ∈ cT := mem_coloredIsoTotalityClause.2 ⟨0, rfl, rfl⟩
      have hu_2 : ((u, 2), true) ∈ cT := mem_coloredIsoTotalityClause.2 ⟨2, rfl, rfl⟩
      have hr₁_2 : ((u, 2), true) ∈ r₁ := Clause.mem_resolvent.2 (Or.inl ⟨hu_2, by simp⟩)
      have hr₁_sub : ∀ l ∈ r₁, l = ((u, 1), true) ∨ l = ((u, 2), true) := by
        intro l hl
        rcases Clause.mem_resolvent.1 hl with ⟨hlT, hne⟩ | ⟨hl0, hne⟩
        · obtain ⟨z, -, rfl⟩ := mem_coloredIsoTotalityClause.1 hlT
          fin_cases z
          · exact absurd rfl hne
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exact absurd (hc₀_sub l hl0) hne
      have hr₂_sub : ∀ l ∈ r₂, l = ((u, 1), true) := by
        intro l hl
        rcases Clause.mem_resolvent.1 hl with ⟨hl1, hne⟩ | ⟨hl2, hne⟩
        · rcases hr₁_sub l hl1 with rfl | rfl
          · rfl
          · exact absurd rfl hne
        · exact absurd (hc₂_sub l hl2) hne
      have hbase : k3p3CNF.IsProof (cT :: (ls₀ ++ ls₂)) := (hp₀.append hp₂).mem hT
      have hp₁' : k3p3CNF.IsProof (r₁ :: cT :: (ls₀ ++ ls₂)) :=
        hbase.resolvent (u, 0) List.mem_cons_self
          (List.mem_cons_of_mem _ (List.mem_append_left _ hc₀)) hu_0 h0
      have hp₂' : k3p3CNF.IsProof (r₂ :: r₁ :: cT :: (ls₀ ++ ls₂)) :=
        hp₁'.resolvent (u, 2) List.mem_cons_self
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hc₂)))
          hr₁_2 h2
      refine Or.inr ⟨r₂ :: r₁ :: cT :: (ls₀ ++ ls₂), hp₂', ⟨r₂, List.mem_cons_self, hr₂_sub⟩,
        fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact k3p3_width_le_of_sub (S := {((u, 1), true)}) (fun l hl => by simp [hr₂_sub l hl])
          (by simp)
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact k3p3_width_le_of_sub (S := {((u, 1), true), ((u, 2), true)})
            (fun l hl => by rcases hr₁_sub l hl with rfl | rfl <;> simp)
            (Finset.card_le_two.trans (by decide))
        · rcases List.mem_cons.1 hc with rfl | hc
          · exact (width_le_of_mem_coloredIsoCNF hcol3 hcol3 hT).trans (by decide)
          · exact (List.mem_append.1 hc).elim (hw₀ c) (hw₂ c)
    · have hnil : c₂ = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => h2 (hc₂_sub l hl ▸ hl)
      exact Or.inl ⟨ls₂, hp₂, hnil ▸ hc₂, hw₂⟩
  · have hnil : c₀ = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => h0 (hc₀_sub l hl ▸ hl)
    exact Or.inl ⟨ls₀, hp₀, hnil ▸ hc₀, hw₀⟩

/-- `K_3` and `P_3` are non-isomorphic, so their graph isomorphism CNF is unsatisfiable and admits
an explicit width-`3` resolution refutation. -/
example : ¬ k3p3CNF.Satisfiable ∧ k3p3CNF.RefutableInWidth 3 := by
  have hnoniso : IsEmpty ((⊤ : SimpleGraph (Fin 3)) ≃g pathThree) := by
    refine ⟨fun e => ?_⟩
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj (e.symm 0) (e.symm 2) := by
      simp [e.symm.injective.ne (by decide : (0 : Fin 3) ≠ 2)]
    have hp := e.map_adj_iff.2 hadj
    rw [e.apply_symm_apply, e.apply_symm_apply] at hp
    simp [pathThree] at hp
  refine ⟨not_satisfiable_coloredIsoCNF_of_isEmpty hnoniso _ _, ?_⟩
  rcases k3p3_derive_pos_mid (u := 0) (v₁ := 1) (v₂ := 2) (by decide) (by decide) (by decide) with
      href | ⟨ls₀, hp₀, ⟨d₀, hd₀, hd₀_sub⟩, hw₀⟩
  · exact href
  rcases k3p3_derive_pos_mid (u := 1) (v₁ := 0) (v₂ := 2) (by decide) (by decide) (by decide) with
      href | ⟨ls₁, hp₁, ⟨d₁, hd₁, hd₁_sub⟩, hw₁⟩
  · exact href
  by_cases h0 : ((0, 1), true) ∈ d₀
  swap
  · have hnil : d₀ = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => h0 (hd₀_sub l hl ▸ hl)
    exact ⟨ls₀, hp₀, hnil ▸ hd₀, hw₀⟩
  by_cases h1 : ((1, 1), true) ∈ d₁
  swap
  · have hnil : d₁ = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => h1 (hd₁_sub l hl ▸ hl)
    exact ⟨ls₁, hp₁, hnil ▸ hd₁, hw₁⟩
  let cI : Clause (Fin 3 × Fin 3) := coloredIsoPairClause (0 : Fin 3) (1 : Fin 3) 1 1
  let r₁ := d₀.resolvent cI (0, 1)
  let r₂ := d₁.resolvent r₁ (1, 1)
  have hr₁_sub : ∀ l ∈ r₁, l = ((1, 1), false) := by
    intro l hl
    rcases Clause.mem_resolvent.1 hl with ⟨hl0, hne⟩ | ⟨hlI, hne⟩
    · exact absurd (hd₀_sub l hl0) hne
    · simp only [cI, coloredIsoPairClause, List.mem_cons, List.not_mem_nil, or_false] at hlI
      rcases hlI with rfl | rfl
      · exact absurd rfl hne
      · rfl
  have hr₁_mem : ((1, 1), false) ∈ r₁ :=
    Clause.mem_resolvent.2 (Or.inr ⟨by simp [cI, coloredIsoPairClause], by decide⟩)
  have hr₂_nil : r₂ = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    rcases Clause.mem_resolvent.1 hl with ⟨hl1, hne⟩ | ⟨hlr, hne⟩
    · exact hne (hd₁_sub l hl1)
    · exact hne (hr₁_sub l hlr)
  have hbase : k3p3CNF.IsProof (cI :: (ls₀ ++ ls₁)) :=
    (hp₀.append hp₁).mem (k3p3_mem_inj (by decide))
  have hp_r₁ : k3p3CNF.IsProof (r₁ :: cI :: (ls₀ ++ ls₁)) :=
    hbase.resolvent (0, 1) (List.mem_cons_of_mem _ (List.mem_append_left _ hd₀))
      List.mem_cons_self h0 (by simp [cI, coloredIsoPairClause])
  have hp_r₂ : k3p3CNF.IsProof (r₂ :: r₁ :: cI :: (ls₀ ++ ls₁)) :=
    hp_r₁.resolvent (1, 1)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hd₁)))
      List.mem_cons_self h1 hr₁_mem
  refine ⟨r₂ :: r₁ :: cI :: (ls₀ ++ ls₁), hp_r₂, hr₂_nil ▸ List.mem_cons_self, fun c hc => ?_⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · simp [hr₂_nil]
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact k3p3_width_le_of_sub (S := {((1, 1), false)}) (fun l hl => by simp [hr₁_sub l hl])
        (by simp)
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact (width_coloredIsoPairClause_le ..).trans (by decide)
      · exact (List.mem_append.1 hc).elim (hw₀ c) (hw₁ c)

/-! ### Concrete `torusGraph 21` non-vacuity check (`maxClauseWidth ≤ 8 < 9 < 10 ≤ width_lb`) -/

/-- At `n = 21` (`d = 9`, `2 * 9 + 3 = 21`), `torusColoredIsoCNF 21` has axiom width at most `8`,
at most `112 * 21 ^ 2 = 49392` variables, is unsatisfiable, and every resolution refutation has
width at least `10` (strictly exceeding the axiom width `8`) and clause space at least `5`. -/
example :
    (∀ cl ∈ torusColoredIsoCNF 21, cl.width ≤ 8) ∧
      (torusColoredIsoCNF 21).vars.toFinset.card ≤ 49392 ∧
      ¬ (torusColoredIsoCNF 21).Satisfiable ∧
      ¬ (torusColoredIsoCNF 21).RefutableInWidth 9 ∧
      (∀ w, (torusColoredIsoCNF 21).RefutableInWidth w → 10 ≤ w) ∧
      ∀ s, (torusColoredIsoCNF 21).RefutableInSpace s → 5 ≤ s := by
  obtain ⟨hax, hvars, hunsat, hnow, hw, hs⟩ :=
    torusColoredIsoCNF_bounds (n := 21) (d := 9) (by omega)
  exact ⟨hax, hvars, hunsat, hnow, hw, fun s h => by have := hs s h; omega⟩

end CslibFrontierTests.Logics.Propositional.Resolution.GraphIsomorphism
end

/-! ## Logics/Propositional/Resolution/FusionInterpolation.lean -/

section
/-!
# Tests: Proof-Complexity Fusion (Resolution Pair-Cover & `MonRealDAG` Sublevel Fusion)

Non-vacuity witnesses for `CslibFrontier.Logics.Propositional.Resolution.FusionInterpolation`:

1. `Fin 2` XOR-vs-EQ split CNF with explicit Resolution refutation: monotone `pairCoverComplexity`
   equals `⊤` (witnessed by a principal semifilter), whereas `exists_literal_pairCover` yields a
   literal `PairCover` of length at most `ls.length`.
2. `Fin 2` strict-promise-gap monotone split CNF (`(false, true)` lies outside `U_yes ∪ V_no`),
   exercising `exists_monotone_pairCover_of_positive` and `PairCover.separates_toCircuit`.
3. Concrete `MonRealDAG 2 ℤ` using a `.unary` Chvátal–Gomory division gate `(· / 2)` and a single
   `.bin` addition gate, verifying `exists_pairCover_of_image_card_le` (`≤ 1` pair).
4. Unconditional `n = 14, t = 28` Rosenbloom slice crossover (`3249 < 3432 = Nat.choose 14 7`
   checked by `decide`), yielding a monotone slice function with `MonRealDAG` `binCount = 27` and
   non-monotone literal `pairCoverComplexity > 28`.
-/

open Cslib Cslib.Circuits Cslib.Circuits.Fusion Cslib.Logic.PL Cslib.Logic.PL.CuttingPlanes

namespace CslibFrontierTests.Logics.Propositional.Resolution.FusionInterpolation

/-! ### 1. `Fin 2` XOR-vs-EQ Split CNF: Monotone `⊤` vs. Factor-1 Literal `PairCover` -/

private def xorA : CNF (Fin 2 ⊕ Unit) :=
  [[(.inr (), true)],
   [(.inr (), false), (.inl 0, true), (.inl 1, true)],
   [(.inr (), false), (.inl 0, false), (.inl 1, false)]]

private def eqB : CNF (Fin 2 ⊕ Unit) :=
  [[(.inr (), true)],
   [(.inr (), false), (.inl 0, false), (.inl 1, true)],
   [(.inr (), false), (.inl 0, true), (.inl 1, false)]]

private abbrev vx0 : Fin 2 ⊕ (Unit ⊕ Unit) := .inl 0
private abbrev vx1 : Fin 2 ⊕ (Unit ⊕ Unit) := .inl 1
private abbrev vy : Fin 2 ⊕ (Unit ⊕ Unit) := .inr (.inl ())
private abbrev vz : Fin 2 ⊕ (Unit ⊕ Unit) := .inr (.inr ())

private theorem xorEq_isProof : (xorA.appendShared eqB).IsProof
    [[],
     [(vx1, false), (vx1, false)],
     [(vx1, true), (vx1, true)],
     [(vx0, false), (vx1, false)],
     [(vx0, true), (vx1, false)],
     [(vx0, false), (vx1, true)],
     [(vx0, true), (vx1, true)],
     [(vz, false), (vx0, true), (vx1, false)],
     [(vz, false), (vx0, false), (vx1, true)],
     [(vz, true)],
     [(vy, false), (vx0, false), (vx1, false)],
     [(vy, false), (vx0, true), (vx1, true)],
     [(vy, true)]] := by
  have h6 : (xorA.appendShared eqB).IsProof
      [[(vz, false), (vx0, true), (vx1, false)],
       [(vz, false), (vx0, false), (vx1, true)],
       [(vz, true)],
       [(vy, false), (vx0, false), (vx1, false)],
       [(vy, false), (vx0, true), (vx1, true)],
       [(vy, true)]] :=
    (((((CNF.IsProof.nil.mem (by decide)).mem (by decide)).mem (by decide)).mem (by decide)).mem
      (by decide)).mem (by decide)
  have h7 := h6.resolvent (c₁ := [(vy, true)])
    (c₂ := [(vy, false), (vx0, true), (vx1, true)]) vy
    (by decide) (by decide) (by decide) (by decide)
  have h8 := h7.resolvent (c₁ := [(vz, true)])
    (c₂ := [(vz, false), (vx0, false), (vx1, true)]) vz
    (by decide) (by decide) (by decide) (by decide)
  have h9 := h8.resolvent (c₁ := [(vz, true)])
    (c₂ := [(vz, false), (vx0, true), (vx1, false)]) vz
    (by decide) (by decide) (by decide) (by decide)
  have h10 := h9.resolvent (c₁ := [(vy, true)])
    (c₂ := [(vy, false), (vx0, false), (vx1, false)]) vy
    (by decide) (by decide) (by decide) (by decide)
  have h11 := h10.resolvent (c₁ := [(vx0, true), (vx1, true)])
    (c₂ := [(vx0, false), (vx1, true)]) vx0 (by decide) (by decide) (by decide) (by decide)
  have h12 := h11.resolvent (c₁ := [(vx0, true), (vx1, false)])
    (c₂ := [(vx0, false), (vx1, false)]) vx0 (by decide) (by decide) (by decide) (by decide)
  exact h12.resolvent (c₁ := [(vx1, true), (vx1, true)]) (c₂ := [(vx1, false), (vx1, false)]) vx1
    (by decide) (by decide) (by decide) (by decide)

/-- Literal `PairCover` extracted from the 13-line XOR-vs-EQ refutation has length `≤ 13`. -/
example : ∃ cover : PairCover (sepTarget xorA.sharedProj eqB.sharedProj)
    (sepSources xorA.sharedProj eqB.sharedProj Boolean.AltFormula.literals),
    cover.pairs.length ≤ 13 :=
  xorEq_isProof.exists_literal_pairCover (by decide)

/-- Over positive coordinates alone, no `PairCover` separates `xorA.sharedProj` from
`eqB.sharedProj`: the principal semifilter at `(true, true)` covers `(true, false)` and preserves
every pair. -/
example : pairCoverComplexity (sepTarget xorA.sharedProj eqB.sharedProj)
    (sepSources xorA.sharedProj eqB.sharedProj fun x i => x i) = ⊤ := by
  have hu : (fun i : Fin 2 => decide (i = 0)) ∈ xorA.sharedProj :=
    ⟨fun _ => true, by decide⟩
  have hvB : (fun _ : Fin 2 => true) ∈ eqB.sharedProj :=
    ⟨fun _ => true, by decide⟩
  have hvNotA : (fun _ : Fin 2 => true) ∉ xorA.sharedProj := by
    rintro ⟨y, hy⟩
    cases hy0 : y () <;> simp only [xorA, CNF.eval, Clause.eval, Literal.eval, List.all_cons,
      List.any_cons, List.all_nil, List.any_nil, Sum.elim_inl, Sum.elim_inr, hy0] at hy <;>
      exact Bool.noConfusion hy
  let vPt : ↥((sepTarget xorA.sharedProj eqB.sharedProj)ᶜ) :=
    ⟨⟨fun _ => true, Or.inr hvB⟩, hvNotA⟩
  let F : Semifilter ↥((sepTarget xorA.sharedProj eqB.sharedProj)ᶜ) :=
    { toFun := fun s => vPt ∈ s
      monotone' := fun _ _ h hmem => h hmem
      map_top' := eq_true trivial
      map_bot' := eq_false id }
  let w : SemifilterWitness (sepTarget xorA.sharedProj eqB.sharedProj)
      (sepSources xorA.sharedProj eqB.sharedProj fun x i => x i) :=
    { point := ⟨⟨fun i => decide (i = 0), Or.inl hu⟩, hu⟩
      filter := F
      admissible_filter := trivial
      above := fun _ _ => rfl }
  refine iInf_eq_top.mpr fun cover => False.elim (cover.isCover w fun _ _ h1 h2 => ⟨h1, h2⟩)

/-! ### 2. Strict-Promise-Gap Monotone Split CNF & `CliqueColoring` -/

private def monA : CNF (Fin 2 ⊕ Unit) :=
  [[(.inl 0, true)], [(.inl 1, true)]]

private def monB : CNF (Fin 2 ⊕ Unit) :=
  [[(.inl 0, false)], [(.inl 1, false)]]

private theorem mon_isProof : (monA.appendShared monB).IsProof
    [[], [(vx0, false)], [(vx0, true)]] := by
  have h2 : (monA.appendShared monB).IsProof [[(vx0, false)], [(vx0, true)]] :=
    (CNF.IsProof.nil.mem (by decide)).mem (by decide)
  exact h2.resolvent (c₁ := [(vx0, true)]) (c₂ := [(vx0, false)]) vx0
    (by decide) (by decide) (by decide) (by decide)

/-- `(false, true)` lies strictly outside `monA.sharedProj ∪ monB.sharedProj` (non-total promise),
and monotone Fusion extracts a cover of length `≤ 3` whose compiled circuit separates
`monA.sharedProj` from `monB.sharedProj`. -/
example : (fun i : Fin 2 => decide (i = 1)) ∉ monA.sharedProj ∪ monB.sharedProj ∧
    ∃ cover : PairCover (sepTarget monA.sharedProj monB.sharedProj)
      (sepSources monA.sharedProj monB.sharedProj fun x i => x i),
      cover.pairs.length ≤ 3 ∧
      (∀ u ∈ monA.sharedProj, cover.toCircuit.eval Monotone.interpretation u 0 = true) ∧
      (∀ v ∈ monB.sharedProj, cover.toCircuit.eval Monotone.interpretation v 0 = false) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨y, hy⟩ | ⟨z, hz⟩)
    · simp only [monA, CNF.eval, Clause.eval, Literal.eval, List.all_cons, List.any_cons,
        List.all_nil, List.any_nil, Sum.elim_inl] at hy
      exact Bool.noConfusion hy
    · simp only [monB, CNF.eval, Clause.eval, Literal.eval, List.all_cons, List.any_cons,
        List.all_nil, List.any_nil, Sum.elim_inl] at hz
      exact Bool.noConfusion hz
  · have hpos : ∀ d ∈ monA, ∀ i b, (.inl i, b) ∈ d → b = true := by decide
    obtain ⟨cover, hlen⟩ := mon_isProof.exists_monotone_pairCover_of_positive (by decide) hpos
    have hdisj : Disjoint monA.sharedProj monB.sharedProj := by
      rw [Set.disjoint_left]
      intro a ⟨y, hy⟩ ⟨z, hz⟩
      exact (CNF.IsProof.exists_interpolant mon_isProof (by decide)).elim fun _ hC =>
        Bool.noConfusion ((hC.right.left a y hy).symm.trans (hC.right.right a z hz))
    obtain ⟨hU, hV⟩ := cover.separates_toCircuit hdisj
    exact ⟨cover, hlen, hU, hV⟩

/-! ### 3. `MonRealDAG` Sublevel Fusion with Chvátal–Gomory Division -/

private def cgAndDAG : MonRealDAG 2 ℤ where
  size := 4
  hPos := by decide
  gates t :=
    if h0 : t.val = 0 then .var 0 0 1 (by decide)
    else if h1 : t.val = 1 then .var 1 0 1 (by decide)
    else if h2 : t.val = 2 then
      .bin ⟨0, by omega⟩ ⟨1, by omega⟩ (· + ·) (fun _ _ _ _ ha hb => add_le_add ha hb)
    else
      .unary ⟨2, by omega⟩ (fun a => a / 2) (fun _ _ h => Int.ediv_le_ediv (by omega) h)

private theorem cgAndDAG_binCount : cgAndDAG.binCount = 1 := by decide

private theorem cgAndDAG_eval (x : BitString 2) :
    (1 : ℤ) ≤ cgAndDAG.eval x ↔ x 0 = true ∧ x 1 = true := by
  have h0 : cgAndDAG.evalWire x ⟨0, by decide⟩ = if x 0 then 1 else 0 :=
    cgAndDAG.evalWire_var x ⟨0, by decide⟩ 0 0 1 (by decide) rfl
  have h1 : cgAndDAG.evalWire x ⟨1, by decide⟩ = if x 1 then 1 else 0 :=
    cgAndDAG.evalWire_var x ⟨1, by decide⟩ 1 0 1 (by decide) rfl
  have h2 : cgAndDAG.evalWire x ⟨2, by decide⟩ =
      cgAndDAG.evalWire x ⟨0, by decide⟩ + cgAndDAG.evalWire x ⟨1, by decide⟩ :=
    cgAndDAG.evalWire_bin x ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (· + ·)
      (fun _ _ _ _ ha hb => add_le_add ha hb) rfl
  have h3 : cgAndDAG.eval x = cgAndDAG.evalWire x ⟨2, by decide⟩ / 2 :=
    cgAndDAG.evalWire_unary x ⟨3, by decide⟩ ⟨2, by decide⟩ (fun a => a / 2)
      (fun _ _ h => Int.ediv_le_ediv (by omega) h) rfl
  rw [h3, h2, h0, h1]
  cases x 0 <;> cases x 1 <;> decide

/-- Bounded-range sublevel collapse on `cgAndDAG`: the `.unary (· / 2)` Chvátal–Gomory division
costs `0`, yielding a static Boolean `PairCover` of length `≤ 1 * 1 ^ 2 = 1`. -/
example : ∃ cover : PairCover
    (sepTarget {x : BitString 2 | x 0 = true ∧ x 1 = true}
      {x : BitString 2 | ¬ (x 0 = true ∧ x 1 = true)})
    (sepSources {x : BitString 2 | x 0 = true ∧ x 1 = true}
      {x : BitString 2 | ¬ (x 0 = true ∧ x 1 = true)} fun x i => x i),
    cover.pairs.length ≤ 1 := by
  let U : Set (BitString 2) := {x | x 0 = true ∧ x 1 = true}
  let V : Set (BitString 2) := {x | ¬ (x 0 = true ∧ x 1 = true)}
  have hrange : ∀ t : Fin cgAndDAG.size, ∃ S : Finset ℤ, S.card ≤ 1 ∧
      ∀ u ∈ U, cgAndDAG.evalWire u t ∈ S := by
    intro t
    refine ⟨{cgAndDAG.evalWire (fun _ => true) t}, (Finset.card_singleton _).le, fun u hu => ?_⟩
    have hueq : u = fun _ => true := funext fun i => by
      fin_cases i
      · exact hu.left
      · exact hu.right
    rw [hueq]
    exact Finset.mem_singleton_self _
  obtain ⟨cover, hlen⟩ := cgAndDAG.exists_pairCover_of_image_card_le (U_yes := U) (V_no := V)
    (1 : ℤ) (fun u hu => (cgAndDAG_eval u).mpr hu)
    (fun v hv hle => hv ((cgAndDAG_eval v).mp hle)) hrange
  rw [cgAndDAG_binCount] at hlen
  exact ⟨cover, hlen⟩

/-! ### 4. Concrete `n = 14, t = 28` Rosenbloom Slice Crossover (`27` vs. `≥ 29`) -/

/-- Unconditional finite crossover at `n = 14, t = 28`: `3249 < 3432 = Nat.choose 14 7`, yielding a
monotone slice function computed by a `MonRealDAG 14 ℤ` with `27` binary gates whose non-monotone
literal `pairCoverComplexity` strictly exceeds `28`. -/
example : ∃ (f : BitString 14 → Bool) (D : MonRealDAG 14 ℤ),
    Monotone f ∧ D.binCount = 27 ∧
    (∀ x, (1 : ℤ) ≤ D.eval x ↔ f x = true) ∧
    (28 : ℕ∞) < pairCoverComplexity {x | f x = true}
      (fun i => {x | Boolean.AltFormula.literals x i = true}) :=
  exists_monotone_slice_monRealDAG_linear_and_lt_pairCoverComplexity (n := 14) (t := 28)
    (by decide) (by decide)

end CslibFrontierTests.Logics.Propositional.Resolution.FusionInterpolation
end

/-! ## Logics/Propositional/Resolution/PyramidOrPebbling.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Resolution.PyramidOrPebbling

open Cslib Cslib.Logic.PL Cslib.Pebbling
open Cslib.Logic.PL.CNF.PyramidOrPebbling

/-- Explicit computable bijection `Fin n × Bool ≃ Fin (2 * n)` for test relabelings. -/
def finBoolEquiv (n : ℕ) : Fin n × Bool ≃ Fin (2 * n) where
  toFun
    | (v, b) => ⟨2 * v.val + (if b then 1 else 0), by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [↓reduceIte]
        omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1))
  left_inv
    | (v, b) => by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        apply Prod.ext
        · apply Fin.ext
          dsimp only
          omega
        · have hmod : (2 * v.val) % 2 = 0 := by omega
          simp only [hmod, Nat.zero_ne_one, decide_false]
      · simp only [↓reduceIte]
        apply Prod.ext
        · apply Fin.ext
          dsimp only
          omega
        · have hmod : (2 * v.val + 1) % 2 = 1 := by omega
          simp only [hmod, decide_true]
  right_inv i := by
    apply Fin.ext
    dsimp only
    by_cases h : i.val % 2 = 1
    · simp only [h, decide_true, ↓reduceIte]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

/-! ### Height `h = 0` witnesses (`pyramidOrPebblingCNF 0` and `pyramidOrPebblingCNFFin 0`) -/

/-- Height-0 concrete witness: exact length `3`, width `≤ 2`, size-`5` width-`2` general
Resolution refutation, and unsatisfiability for both `pyramidOrPebblingCNF 0` and
`pyramidOrPebblingCNFFin 0`. -/
theorem height0_base_and_fin_witness :
    ¬ (pyramidOrPebblingCNF 0).Satisfiable ∧
    (pyramidOrPebblingCNF 0).length = 3 ∧
    (∀ c ∈ pyramidOrPebblingCNF 0, c.width ≤ 2) ∧
    (pyramidOrPebblingCNF 0).RefutableInSize 5 ∧
    (pyramidOrPebblingCNF 0).RefutableInWidth 2 ∧
    ¬ (pyramidOrPebblingCNFFin 0).Satisfiable ∧
    (pyramidOrPebblingCNFFin 0).length = 3 ∧
    (pyramidOrPebblingCNFFin 0).RefutableInSize 5 ∧
    (pyramidOrPebblingCNFFin 0).RefutableInWidth 2 := by
  let φF := pyramidOrPebblingCNFFin 0
  let c₀ : Clause (Fin 2) := [((0 : Fin 2), true), ((1 : Fin 2), true)]
  let c₁ : Clause (Fin 2) := [((0 : Fin 2), false)]
  let c₂ : Clause (Fin 2) := [((1 : Fin 2), false)]
  let c₃ : Clause (Fin 2) := [((1 : Fin 2), true)]
  have hproofF : CNF.IsProof φF [[], c₃, c₂, c₁, c₀] := by
    have h0 : CNF.IsProof φF [c₀] := CNF.IsProof.mem CNF.IsProof.nil (by decide)
    have h1 : CNF.IsProof φF [c₁, c₀] := CNF.IsProof.mem h0 (by decide)
    have h2 : CNF.IsProof φF [c₂, c₁, c₀] := CNF.IsProof.mem h1 (by decide)
    have hres1 : c₀.resolvent c₁ 0 = c₃ := by decide
    have h3 : CNF.IsProof φF [c₃, c₂, c₁, c₀] := by
      rw [← hres1]
      exact CNF.IsProof.resolvent 0 h2 (by decide) (by decide) (by decide) (by decide)
    have hres2 : c₃.resolvent c₂ 1 = [] := by decide
    rw [← hres2]
    exact CNF.IsProof.resolvent 1 h3 (by decide) (by decide) (by decide) (by decide)
  have hdeg0 : ∀ v ∈ PyramidVertex.vertices 0, (PyramidVertex.preds 0 v).length ≤ 0 := fun v _ => by
    have hlv : v.level = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) v.le)
    simp [PyramidVertex.length_preds, hlv]
  have hunsat : ¬ (pyramidOrPebblingCNF 0).Satisfiable :=
    not_satisfiable_pyramidOrPebblingCNF 0
  have hunsatF : ¬ φF.Satisfiable := fun hsat =>
    hunsat ((CNF.satisfiable_relabel (pyramidOrVarEquiv 0).injective _).mp hsat)
  have hlenF : φF.length = 3 := by decide
  have hsizeF : φF.RefutableInSize 5 := ⟨[[], c₃, c₂, c₁, c₀], hproofF, List.Mem.head _, by decide⟩
  have hrwidF : φF.RefutableInWidth 2 :=
    ⟨[[], c₃, c₂, c₁, c₀], hproofF, List.Mem.head _, by decide⟩
  exact ⟨hunsat, pyramidOrPebblingCNF_length 0,
    fun _ hc => width_le_of_mem_orPebblingCNF (d := 0) hdeg0 hc,
    CNF.RefutableInSize.of_relabel (pyramidOrVarEquiv 0).injective hsizeF,
    refutableInWidth_orPebblingCNF (PyramidVertex.vertices 0) (PyramidVertex.preds 0)
      (PyramidVertex.top 0) 0 (isTopoOrdered_pyramidVertices 0)
      (PyramidVertex.mem_vertices 0 _) hdeg0,
    hunsatF, hlenF, hsizeF, hrwidF⟩

/-- Height-0 explicit tree-like `Derivation []` (size `5`) and DPLL witness (`leafCount = 3`). -/
theorem height0_tree_and_dpll_witness :
    ∃ (d : (pyramidOrPebblingCNF 0).Derivation [])
      (t : DecisionTree (PyramidVertex 0 × Bool) (Clause (PyramidVertex 0 × Bool))),
      d.size = 5 ∧ t.FindsFalsifiedClause (pyramidOrPebblingCNF 0) ∧ t.leafCount = 3 := by
  let φF := pyramidOrPebblingCNFFin 0
  let c₀ : Clause (Fin 2) := [((0 : Fin 2), true), ((1 : Fin 2), true)]
  let c₁ : Clause (Fin 2) := [((0 : Fin 2), false)]
  let c₂ : Clause (Fin 2) := [((1 : Fin 2), false)]
  let d0 : φF.Derivation c₀ := CNF.Derivation.mem (by decide)
  let d1 : φF.Derivation c₁ := CNF.Derivation.mem (by decide)
  let d2 : φF.Derivation c₂ := CNF.Derivation.mem (by decide)
  let d3 : φF.Derivation (c₀.resolvent c₁ 0) :=
    CNF.Derivation.resolvent 0 d0 d1 (by decide) (by decide)
  have hnil : (c₀.resolvent c₁ 0).resolvent c₂ 1 = [] := by decide
  let dF : φF.Derivation [] := hnil ▸ CNF.Derivation.resolvent 1 d3 d2 (by decide) (by decide)
  have hsizeF : dF.size = 5 := rfl
  rcases CNF.Derivation.exists_size_eq_of_relabel (pyramidOrVarEquiv 0).injective dF with
    ⟨d, hdsize⟩
  have hsz : d.size = 5 := hdsize.trans hsizeF
  have hleaf : d.toDecisionTree.leafCount = 3 := by
    have h2 := d.two_mul_leafCount_toDecisionTree
    omega
  exact ⟨d, d.toDecisionTree, hsz, d.findsFalsifiedClause_toDecisionTree, hleaf⟩

/-! ### Height `h = 1` witnesses (`length = 8`, `width ≤ 4` & width-4 attainment,
`RefutableInSize 16`, explicit tree-like `Derivation []` size `17`, DPLL leafCount `9`) -/

/-- Explicit tree-like Resolution refutation of `pyramidOrPebblingCNFFin 1`. -/
def height1_fin_derivation : (pyramidOrPebblingCNFFin 1).Derivation [] :=
  let s0 : Clause (Fin 6) := [(2, true), (3, true)]
  let s1 : Clause (Fin 6) := [(4, true), (5, true)]
  let tff : Clause (Fin 6) := [(4, false), (2, false), (0, true), (1, true)]
  let tft : Clause (Fin 6) := [(5, false), (2, false), (0, true), (1, true)]
  let ttf : Clause (Fin 6) := [(4, false), (3, false), (0, true), (1, true)]
  let ttt : Clause (Fin 6) := [(5, false), (3, false), (0, true), (1, true)]
  let kf : Clause (Fin 6) := [(0, false)]
  let kt : Clause (Fin 6) := [(1, false)]
  let ds0 : (pyramidOrPebblingCNFFin 1).Derivation s0 := CNF.Derivation.mem (by decide)
  let ds1 : (pyramidOrPebblingCNFFin 1).Derivation s1 := CNF.Derivation.mem (by decide)
  let dtff : (pyramidOrPebblingCNFFin 1).Derivation tff := CNF.Derivation.mem (by decide)
  let dtft : (pyramidOrPebblingCNFFin 1).Derivation tft := CNF.Derivation.mem (by decide)
  let dttf : (pyramidOrPebblingCNFFin 1).Derivation ttf := CNF.Derivation.mem (by decide)
  let dttt : (pyramidOrPebblingCNFFin 1).Derivation ttt := CNF.Derivation.mem (by decide)
  let dkf : (pyramidOrPebblingCNFFin 1).Derivation kf := CNF.Derivation.mem (by decide)
  let dkt : (pyramidOrPebblingCNFFin 1).Derivation kt := CNF.Derivation.mem (by decide)
  let da1 := CNF.Derivation.resolvent (2 : Fin 6) ds0 dtff (by decide) (by decide)
  let db1 := CNF.Derivation.resolvent (3 : Fin 6) da1 dttf (by decide) (by decide)
  let da2 := CNF.Derivation.resolvent (2 : Fin 6) ds0 dtft (by decide) (by decide)
  let db2 := CNF.Derivation.resolvent (3 : Fin 6) da2 dttt (by decide) (by decide)
  let dc1 := CNF.Derivation.resolvent (4 : Fin 6) ds1 db1 (by decide) (by decide)
  let dtop := CNF.Derivation.resolvent (5 : Fin 6) dc1 db2 (by decide) (by decide)
  let df1 := CNF.Derivation.resolvent (0 : Fin 6) dtop dkf (by decide) (by decide)
  have hnil :
      ((((s1.resolvent ((s0.resolvent tff 2).resolvent ttf 3) 4).resolvent
          ((s0.resolvent tft 2).resolvent ttt 3) 5).resolvent kf 0).resolvent kt 1) = [] := by
    decide
  hnil ▸ CNF.Derivation.resolvent (1 : Fin 6) df1 dkt (by decide) (by decide)

/-- Height-1 tree-like, DPLL, width-4 attainment, and unsatisfiability witness. -/
theorem height1_tree_dpll_width4_and_unsat :
    (pyramidOrPebblingCNF 1).length = 8 ∧
    (pyramidOrPebblingCNFFin 1).length = 8 ∧
    (∀ c ∈ pyramidOrPebblingCNF 1, c.width ≤ 4) ∧
    (∀ c ∈ pyramidOrPebblingCNFFin 1, c.width ≤ 4) ∧
    (∃ c ∈ pyramidOrPebblingCNFFin 1, c.width = 4) ∧
    (∃ c ∈ pyramidOrPebblingCNF 1, c.width = 4) ∧
    height1_fin_derivation.size = 17 ∧
    height1_fin_derivation.toDecisionTree.FindsFalsifiedClause (pyramidOrPebblingCNFFin 1) ∧
    height1_fin_derivation.toDecisionTree.leafCount = 9 ∧
    (∃ d : (pyramidOrPebblingCNF 1).Derivation [], d.size = 17) ∧
    ¬ (pyramidOrPebblingCNF 1).Satisfiable ∧
    ¬ (pyramidOrPebblingCNFFin 1).Satisfiable := by
  have hdpllF := height1_fin_derivation.findsFalsifiedClause_toDecisionTree
  have hunsat := not_satisfiable_pyramidOrPebblingCNF 1
  have hunsatF : ¬ (pyramidOrPebblingCNFFin 1).Satisfiable := fun hsat =>
    hunsat ((CNF.satisfiable_relabel (pyramidOrVarEquiv 1).injective _).mp hsat)
  have hlenF : (pyramidOrPebblingCNFFin 1).length = 8 := by decide
  have hwidF : ∀ c ∈ pyramidOrPebblingCNFFin 1, c.width ≤ 4 := by decide
  have hw4F : ∃ c ∈ pyramidOrPebblingCNFFin 1, c.width = 4 :=
    ⟨[(4, false), (2, false), (0, true), (1, true)], by decide, by decide⟩
  have hw4Base : ∃ c ∈ pyramidOrPebblingCNF 1, c.width = 4 := by
    rcases hw4F with ⟨cF, hcF, hw⟩
    rcases List.mem_map.mp hcF with ⟨c, hc, rfl⟩
    have hle : c.width ≤ 4 := width_le_four_pyramidOrPebblingCNF 1 hc
    have himg : (c.relabel (pyramidOrVarEquiv 1)).toFinset =
        c.toFinset.image (Prod.map (pyramidOrVarEquiv 1) id) := by
      ext x
      simp only [Clause.relabel, List.mem_toFinset, List.mem_map, Finset.mem_image]
    have hge : 4 ≤ c.width := by
      rw [← hw, Clause.width, Clause.width, himg]
      exact Finset.card_image_le
    exact ⟨c, hc, le_antisymm hle hge⟩
  have hsizeF : height1_fin_derivation.size = 17 := by decide
  rcases CNF.Derivation.exists_size_eq_of_relabel (pyramidOrVarEquiv 1).injective
      height1_fin_derivation with ⟨dBase, hdBase⟩
  exact ⟨pyramidOrPebblingCNF_length 1, hlenF,
    fun _ hc => width_le_four_pyramidOrPebblingCNF 1 hc, hwidF, hw4F, hw4Base, hsizeF, hdpllF,
    by decide, ⟨dBase, hdBase.trans hsizeF⟩, hunsat, hunsatF⟩

/-- Height-1 explicit 16-line, width-4 general Resolution refutation witness. -/
theorem height1_general_resolution_refutation :
    (pyramidOrPebblingCNF 1).RefutableInSize 16 ∧
    (pyramidOrPebblingCNF 1).RefutableInWidth 4 ∧
    (pyramidOrPebblingCNFFin 1).RefutableInSize 16 ∧
    (pyramidOrPebblingCNFFin 1).RefutableInWidth 4 := by
  let φF := pyramidOrPebblingCNFFin 1
  let s0 : Clause (Fin 6) := [(2, true), (3, true)]
  let s1 : Clause (Fin 6) := [(4, true), (5, true)]
  let tff : Clause (Fin 6) := [(4, false), (2, false), (0, true), (1, true)]
  let tft : Clause (Fin 6) := [(5, false), (2, false), (0, true), (1, true)]
  let ttf : Clause (Fin 6) := [(4, false), (3, false), (0, true), (1, true)]
  let ttt : Clause (Fin 6) := [(5, false), (3, false), (0, true), (1, true)]
  let kf : Clause (Fin 6) := [(0, false)]
  let kt : Clause (Fin 6) := [(1, false)]
  let a1 := s0.resolvent tff 2
  let b1 := a1.resolvent ttf 3
  let a2 := s0.resolvent tft 2
  let b2 := a2.resolvent ttt 3
  let c1 := s1.resolvent b1 4
  let topC := c1.resolvent b2 5
  let f1 := topC.resolvent kf 0
  have hnil : f1.resolvent kt 1 = [] := by decide
  have p0 : CNF.IsProof φF [s0] := CNF.IsProof.mem CNF.IsProof.nil (by decide)
  have p1 : CNF.IsProof φF [s1, s0] := CNF.IsProof.mem p0 (by decide)
  have p2 : CNF.IsProof φF [tff, s1, s0] := CNF.IsProof.mem p1 (by decide)
  have p3 : CNF.IsProof φF [tft, tff, s1, s0] := CNF.IsProof.mem p2 (by decide)
  have p4 : CNF.IsProof φF [ttf, tft, tff, s1, s0] := CNF.IsProof.mem p3 (by decide)
  have p5 : CNF.IsProof φF [ttt, ttf, tft, tff, s1, s0] := CNF.IsProof.mem p4 (by decide)
  have p6 : CNF.IsProof φF [kf, ttt, ttf, tft, tff, s1, s0] := CNF.IsProof.mem p5 (by decide)
  have p7 : CNF.IsProof φF [kt, kf, ttt, ttf, tft, tff, s1, s0] := CNF.IsProof.mem p6 (by decide)
  have p8 : CNF.IsProof φF (a1 :: [kt, kf, ttt, ttf, tft, tff, s1, s0]) :=
    CNF.IsProof.resolvent 2 p7 (by decide) (by decide) (by decide) (by decide)
  have p9 : CNF.IsProof φF (b1 :: a1 :: [kt, kf, ttt, ttf, tft, tff, s1, s0]) :=
    CNF.IsProof.resolvent 3 p8 (by decide) (by decide) (by decide) (by decide)
  have p10 : CNF.IsProof φF (a2 :: b1 :: a1 :: [kt, kf, ttt, ttf, tft, tff, s1, s0]) :=
    CNF.IsProof.resolvent 2 p9 (by decide) (by decide) (by decide) (by decide)
  have p11 : CNF.IsProof φF (b2 :: a2 :: b1 :: a1 :: [kt, kf, ttt, ttf, tft, tff, s1, s0]) :=
    CNF.IsProof.resolvent 3 p10 (by decide) (by decide) (by decide) (by decide)
  have p12 :
      CNF.IsProof φF (c1 :: b2 :: a2 :: b1 :: a1 :: [kt, kf, ttt, ttf, tft, tff, s1, s0]) :=
    CNF.IsProof.resolvent 4 p11 (by decide) (by decide) (by decide) (by decide)
  have p13 :
      CNF.IsProof φF (topC :: c1 :: b2 :: a2 :: b1 :: a1 :: [kt, kf, ttt, ttf, tft, tff, s1, s0]) :=
    CNF.IsProof.resolvent 5 p12 (by decide) (by decide) (by decide) (by decide)
  have p14 :
      CNF.IsProof φF
        (f1 :: topC :: c1 :: b2 :: a2 :: b1 :: a1 :: [kt, kf, ttt, ttf, tft, tff, s1, s0]) :=
    CNF.IsProof.resolvent 0 p13 (by decide) (by decide) (by decide) (by decide)
  have p15 :
      CNF.IsProof φF
        ([] :: f1 :: topC :: c1 :: b2 :: a2 :: b1 :: a1 :: [kt, kf, ttt, ttf, tft, tff, s1, s0]) :=
    by
      rw [← hnil]
      exact CNF.IsProof.resolvent 1 p14 (by decide) (by decide) (by decide) (by decide)
  have hsizeF : φF.RefutableInSize 16 := ⟨_, p15, List.Mem.head _, by decide⟩
  have hrwidF : φF.RefutableInWidth 4 := ⟨_, p15, List.Mem.head _, by decide⟩
  exact ⟨CNF.RefutableInSize.of_relabel (pyramidOrVarEquiv 1).injective hsizeF,
    refutableInWidth_pyramidOrPebblingCNF 1, hsizeF, hrwidF⟩

/-! ### Height `h = 2` checks, width-4 attainment, and `pyramidOrVarEquiv` round-trips -/

/-- Height-2 concrete length, width-4 attainment, variable counts, and `pyramidOrVarEquiv`
round-trip witnesses. -/
theorem height2_checks_and_equiv_roundtrip :
    (pyramidOrPebblingCNF 2).length = 17 ∧
    (pyramidOrPebblingCNFFin 2).length = 17 ∧
    (∀ c ∈ pyramidOrPebblingCNF 2, c.width ≤ 4) ∧
    (∀ c ∈ pyramidOrPebblingCNFFin 2, c.width ≤ 4) ∧
    (∃ c ∈ pyramidOrPebblingCNFFin 2, c.width = 4) ∧
    (pyramidOrPebblingCNF 0).vars.toFinset.card = 2 ∧
    (pyramidOrPebblingCNF 1).vars.toFinset.card = 6 ∧
    (pyramidOrPebblingCNF 2).vars.toFinset.card = 12 ∧
    (∀ i : Fin 2, pyramidOrVarEquiv 0 ((pyramidOrVarEquiv 0).symm i) = i) ∧
    (∀ i : Fin 6, pyramidOrVarEquiv 1 ((pyramidOrVarEquiv 1).symm i) = i) ∧
    (∀ i : Fin 12, pyramidOrVarEquiv 2 ((pyramidOrVarEquiv 2).symm i) = i) ∧
    pyramidOrVarEquiv 2 (PyramidVertex.top 2, false) = ⟨0, by omega⟩ ∧
    pyramidOrVarEquiv 2 (PyramidVertex.top 2, true) = ⟨1, by omega⟩ := by
  have hlenF : (pyramidOrPebblingCNFFin 2).length = 17 := by decide
  have hwidF : ∀ c ∈ pyramidOrPebblingCNFFin 2, c.width ≤ 4 := by decide
  have hw4F : ∃ c ∈ pyramidOrPebblingCNFFin 2, c.width = 4 :=
    ⟨[(4, false), (2, false), (0, true), (1, true)], by decide, by decide⟩
  exact ⟨pyramidOrPebblingCNF_length 2, hlenF,
    fun _ hc => width_le_four_pyramidOrPebblingCNF 2 hc, hwidF, hw4F,
    card_vars_pyramidOrPebblingCNF 0,
    card_vars_pyramidOrPebblingCNF 1,
    card_vars_pyramidOrPebblingCNF 2,
    (pyramidOrVarEquiv 0).apply_symm_apply,
    (pyramidOrVarEquiv 1).apply_symm_apply,
    (pyramidOrVarEquiv 2).apply_symm_apply, rfl, rfl⟩

/-! ### Direct instantiations of the unconditional separation theorems -/

/-- Direct concrete instantiations of `pyramid_or_pebbling_tree_vs_general_resolution_separation`,
`pyramidOrPebblingCNFFin_separation` (at both `h = 0` and `h = 2`), and
`pyramidOrPebblingCNFFin_superpolynomial_separation`. -/
theorem unconditional_separation_instantiations :
    ((∀ d : (pyramidOrPebblingCNF 0).Derivation [], 4 ≤ d.size + 1) ∧
      (∀ t : DecisionTree (PyramidVertex 0 × Bool) (Clause (PyramidVertex 0 × Bool)),
        t.FindsFalsifiedClause (pyramidOrPebblingCNF 0) → 2 ≤ t.leafCount) ∧
      (∀ d : (pyramidOrPebblingCNFFin 0).Derivation [], 4 ≤ d.size + 1) ∧
      (∀ t : DecisionTree (Fin 2) (Clause (Fin 2)),
        t.FindsFalsifiedClause (pyramidOrPebblingCNFFin 0) → 2 ≤ t.leafCount)) ∧
    ((∃ ls : List (Clause (PyramidVertex 2 × Bool)),
        (pyramidOrPebblingCNF 2).IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ 37 ∧ ∀ c ∈ ls, c.width ≤ 4) ∧
      (∀ d : (pyramidOrPebblingCNF 2).Derivation [], 16 ≤ d.size + 1) ∧
      (∀ t : DecisionTree (PyramidVertex 2 × Bool) (Clause (PyramidVertex 2 × Bool)),
        t.FindsFalsifiedClause (pyramidOrPebblingCNF 2) → 8 ≤ t.leafCount)) ∧
    ((∃ ls : List (Clause (Fin 12)),
        (pyramidOrPebblingCNFFin 2).IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ 37 ∧
          ∀ c ∈ ls, c.width ≤ 4) ∧
      (∀ d : (pyramidOrPebblingCNFFin 2).Derivation [], 16 ≤ d.size + 1)) ∧
    (∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h →
      let N := (h + 1) * (h + 2)
      let φ := pyramidOrPebblingCNFFin h
      ¬ φ.Satisfiable ∧
      φ.length ≤ 2 * N ∧
      (∀ c ∈ φ, c.width ≤ 4) ∧
      (∃ ls : List (Clause (Fin N)),
        φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ 5 * N ∧ ∀ c ∈ ls, c.width ≤ 4) ∧
      (∀ d : φ.Derivation [], 1 * N ^ 2 < d.size) ∧
      (∀ t : DecisionTree (Fin N) (Clause (Fin N)),
        t.FindsFalsifiedClause φ → 1 * N ^ 2 < t.leafCount)) := by
  rcases pyramid_or_pebbling_tree_vs_general_resolution_separation 0 with
    ⟨_, _, _, _, htree0, hdpll0⟩
  rcases pyramidOrPebblingCNFFin_separation 0 with ⟨_, _, _, _, htreeF0, hdpllF0⟩
  rcases pyramid_or_pebbling_tree_vs_general_resolution_separation 2 with
    ⟨_, _, _, href2, htree2, hdpll2⟩
  rcases pyramidOrPebblingCNFFin_separation 2 with ⟨_, _, _, hrefF2, htreeF2, _⟩
  exact ⟨⟨htree0, hdpll0, htreeF0, hdpllF0⟩, ⟨href2, htree2, hdpll2⟩,
    ⟨hrefF2, htreeF2⟩, pyramidOrPebblingCNFFin_superpolynomial_separation 2 1⟩

/-! ### General non-pyramid 3-vertex fork DAG witness (`0 → 2 ← 1`) and `Fin 6` relabeling -/

/-- Predecessor map of the 3-vertex fork DAG (`0 → 2 ← 1`). -/
def forkPreds : Fin 3 → List (Fin 3) :=
  fun v => if v = 2 then [0, 1] else []

/-- `∨₂`-pebbling CNF on the 3-vertex fork DAG. -/
def forkCNF : CNF (Fin 3 × Bool) :=
  orPebblingCNF [0, 1, 2] forkPreds 2

private theorem fork_topo : IsTopoOrdered [0, 1, 2] forkPreds := by
  intro l₁ v l₂ hsplit u hu
  cases l₁ with
  | nil =>
    cases hsplit
    simp only [forkPreds, Fin.reduceEq, ↓reduceIte, List.not_mem_nil] at hu
  | cons a l₁' =>
    cases l₁' with
    | nil =>
      cases hsplit
      simp only [forkPreds, Fin.reduceEq, ↓reduceIte, List.not_mem_nil] at hu
    | cons b l₁'' =>
      cases l₁'' with
      | nil =>
        cases hsplit
        simp only [forkPreds, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> decide
      | cons c l₁''' =>
        have hlen := congrArg List.length hsplit
        simp only [List.length_cons, List.length_nil, List.length_append] at hlen
        omega

/-- Non-pyramid 3-vertex fork DAG witness (`0 → 2 ← 1`) exercising general `orPebblingCNF`
upper bounds, width-4 attainment, unsatisfiability, and `Fin 6` relabeling. -/
theorem fork_dag_and_relabel_witness :
    forkCNF.length = 8 ∧
    (∀ c ∈ forkCNF, c.width ≤ 4) ∧
    (∃ c ∈ forkCNF, c.width = 4) ∧
    ¬ forkCNF.Satisfiable ∧
    forkCNF.RefutableInSize 34 ∧
    forkCNF.RefutableInWidth 4 ∧
    (forkCNF.relabel (finBoolEquiv 3)).length = 8 ∧
    (∀ c ∈ forkCNF.relabel (finBoolEquiv 3), c.width ≤ 4) ∧
    ¬ (forkCNF.relabel (finBoolEquiv 3)).Satisfiable := by
  have hlen : forkCNF.length = 8 := by decide
  have hwid : ∀ c ∈ forkCNF, c.width ≤ 4 := by decide
  have hw4 : ∃ c ∈ forkCNF, c.width = 4 :=
    ⟨[((1, false), false), ((0, false), false), ((2, false), true), ((2, true), true)],
      by decide, by decide⟩
  have hunsat : ¬ forkCNF.Satisfiable :=
    not_satisfiable_orPebblingCNF_of_topo fork_topo (by decide)
  have hdeg : ∀ v ∈ ([0, 1, 2] : List (Fin 3)), (forkPreds v).length ≤ 2 := by decide
  have hsize : forkCNF.RefutableInSize 34 :=
    refutableInSize_orPebblingCNF [0, 1, 2] forkPreds 2 2 fork_topo (by decide) hdeg
  have hrwid : forkCNF.RefutableInWidth 4 :=
    refutableInWidth_orPebblingCNF [0, 1, 2] forkPreds 2 2 fork_topo (by decide) hdeg
  refine ⟨hlen, hwid, hw4, hunsat, hsize, hrwid, by decide, by decide, ?_⟩
  intro hsat
  exact hunsat ((CNF.satisfiable_relabel (finBoolEquiv 3).injective forkCNF).mp hsat)

/-! ### Genuinely non-pyramid 4-vertex diamond DAG witness (`0 → 1, 0 → 2, {1, 2} → 3`) -/

/-- Predecessor map of the 4-vertex diamond DAG (`0 → 1, 0 → 2, {1, 2} → 3`). -/
def diamondPreds : Fin 4 → List (Fin 4)
  | 0 => []
  | 1 => [0]
  | 2 => [0]
  | 3 => [1, 2]

/-- `∨₂`-pebbling CNF on the 4-vertex diamond DAG. -/
def diamondCNF : CNF (Fin 4 × Bool) :=
  orPebblingCNF [0, 1, 2, 3] diamondPreds 3

/-- Explicit tree-like Resolution refutation of `diamondCNF`. -/
def diamond_derivation : diamondCNF.Derivation [] :=
  let s0 : Clause (Fin 4 × Bool) := [((0, false), true), ((0, true), true)]
  let v1f : Clause (Fin 4 × Bool) := [((0, false), false), ((1, false), true), ((1, true), true)]
  let v1t : Clause (Fin 4 × Bool) := [((0, true), false), ((1, false), true), ((1, true), true)]
  let v2f : Clause (Fin 4 × Bool) := [((0, false), false), ((2, false), true), ((2, true), true)]
  let v2t : Clause (Fin 4 × Bool) := [((0, true), false), ((2, false), true), ((2, true), true)]
  let tff : Clause (Fin 4 × Bool) :=
    [((2, false), false), ((1, false), false), ((3, false), true), ((3, true), true)]
  let tft : Clause (Fin 4 × Bool) :=
    [((2, true), false), ((1, false), false), ((3, false), true), ((3, true), true)]
  let ttf : Clause (Fin 4 × Bool) :=
    [((2, false), false), ((1, true), false), ((3, false), true), ((3, true), true)]
  let ttt : Clause (Fin 4 × Bool) :=
    [((2, true), false), ((1, true), false), ((3, false), true), ((3, true), true)]
  let kf : Clause (Fin 4 × Bool) := [((3, false), false)]
  let kt : Clause (Fin 4 × Bool) := [((3, true), false)]
  let ds0 : diamondCNF.Derivation s0 := CNF.Derivation.mem (by decide)
  let dv1f : diamondCNF.Derivation v1f := CNF.Derivation.mem (by decide)
  let dv1t : diamondCNF.Derivation v1t := CNF.Derivation.mem (by decide)
  let dv2f : diamondCNF.Derivation v2f := CNF.Derivation.mem (by decide)
  let dv2t : diamondCNF.Derivation v2t := CNF.Derivation.mem (by decide)
  let dtff : diamondCNF.Derivation tff := CNF.Derivation.mem (by decide)
  let dtft : diamondCNF.Derivation tft := CNF.Derivation.mem (by decide)
  let dttf : diamondCNF.Derivation ttf := CNF.Derivation.mem (by decide)
  let dttt : diamondCNF.Derivation ttt := CNF.Derivation.mem (by decide)
  let dkf : diamondCNF.Derivation kf := CNF.Derivation.mem (by decide)
  let dkt : diamondCNF.Derivation kt := CNF.Derivation.mem (by decide)
  let dm1 := CNF.Derivation.resolvent (0, false) ds0 dv1f (by decide) (by decide)
  let dp1 := CNF.Derivation.resolvent (0, true) dm1 dv1t (by decide) (by decide)
  let dm2 := CNF.Derivation.resolvent (0, false) ds0 dv2f (by decide) (by decide)
  let dp2 := CNF.Derivation.resolvent (0, true) dm2 dv2t (by decide) (by decide)
  let da1 := CNF.Derivation.resolvent (1, false) dp1 dtff (by decide) (by decide)
  let db1 := CNF.Derivation.resolvent (1, true) da1 dttf (by decide) (by decide)
  let da2 := CNF.Derivation.resolvent (1, false) dp1 dtft (by decide) (by decide)
  let db2 := CNF.Derivation.resolvent (1, true) da2 dttt (by decide) (by decide)
  let dc1 := CNF.Derivation.resolvent (2, false) dp2 db1 (by decide) (by decide)
  let dtop := CNF.Derivation.resolvent (2, true) dc1 db2 (by decide) (by decide)
  let df1 := CNF.Derivation.resolvent (3, false) dtop dkf (by decide) (by decide)
  have hnil :
      ((((((s0.resolvent v2f (0, false)).resolvent v2t (0, true)).resolvent
            ((((s0.resolvent v1f (0, false)).resolvent v1t (0, true)).resolvent
              tff (1, false)).resolvent ttf (1, true)) (2, false)).resolvent
          ((((s0.resolvent v1f (0, false)).resolvent v1t (0, true)).resolvent
            tft (1, false)).resolvent ttt (1, true)) (2, true)).resolvent
        kf (3, false)).resolvent kt (3, true)) = [] := by decide
  hnil ▸ CNF.Derivation.resolvent (3, true) df1 dkt (by decide) (by decide)

/-- Non-pyramid 4-vertex diamond DAG witness (`0 → 1, 0 → 2, {1, 2} → 3`) with explicit
tree-like derivation, `FindsFalsifiedClause`, width-4 attainment, and `Fin 8` relabeling. -/
theorem diamond_dag_full_witness :
    diamondCNF.length = 11 ∧
    (∀ c ∈ diamondCNF, c.width ≤ 4) ∧
    (∃ c ∈ diamondCNF, c.width = 4) ∧
    ¬ diamondCNF.Satisfiable ∧
    diamond_derivation.toDecisionTree.FindsFalsifiedClause diamondCNF ∧
    (diamondCNF.relabel (finBoolEquiv 4)).length = 11 ∧
    (∀ c ∈ diamondCNF.relabel (finBoolEquiv 4), c.width ≤ 4) ∧
    ¬ (diamondCNF.relabel (finBoolEquiv 4)).Satisfiable := by
  have hdpll := diamond_derivation.findsFalsifiedClause_toDecisionTree
  have hunsat : ¬ diamondCNF.Satisfiable := by
    rintro ⟨σ, hσ⟩
    have hspec := hdpll σ
    have htrue := List.all_eq_true.mp hσ _ hspec.1
    exact Bool.noConfusion (htrue.symm.trans hspec.2)
  have hlen : diamondCNF.length = 11 := by decide
  have hwid : ∀ c ∈ diamondCNF, c.width ≤ 4 := by decide
  have hw4 : ∃ c ∈ diamondCNF, c.width = 4 :=
    ⟨[((2, false), false), ((1, false), false), ((3, false), true), ((3, true), true)],
      by decide, by decide⟩
  refine ⟨hlen, hwid, hw4, hunsat, hdpll, by decide, by decide, ?_⟩
  intro hsat
  exact hunsat ((CNF.satisfiable_relabel (finBoolEquiv 4).injective diamondCNF).mp hsat)

end CslibFrontierTests.Logics.Propositional.Resolution.PyramidOrPebbling
end

/-! ## Logics/Propositional/Resolution/TreeLikePigeonholeTight.lean (`minTreeSize : ℕ∞`) -/

section
namespace CslibFrontierTests.Logics.Propositional.Resolution.MinTreeSize

open Cslib.Logic.PL CNF

/-- Regression witness (`#12408`): `minTreeSize` returns `⊤ : ℕ∞` on satisfiable formulas (`[]`,
`orderingExt 0`, `pigeonhole 2 2`, `functionalPigeonhole 2 2`) rather than `0`, equals `1` on
`[[]]`, and is finite on unsatisfiable `pigeonhole 2 1`. -/
example :
    minTreeSize ([] : CNF (Fin 1)) = ⊤ ∧
      minTreeSize (orderingExt 0) = ⊤ ∧
      minTreeSize (pigeonhole 2 2) = ⊤ ∧
      minTreeSize (functionalPigeonhole 2 2) = ⊤ ∧
      minTreeSize ([[]] : CNF (Fin 1)) = 1 ∧
      minTreeSize (pigeonhole 2 1) ≠ ⊤ := by
  refine ⟨minTreeSize_eq_top_iff_satisfiable.2 ⟨fun _ => false, rfl⟩,
    minTreeSize_eq_top_iff_satisfiable.2 (satisfiable_orderingExt_iff.2 rfl),
    minTreeSize_eq_top_iff_satisfiable.2 (satisfiable_pigeonhole_iff.2 (by decide)),
    minTreeSize_eq_top_iff_satisfiable.2 (satisfiable_functionalPigeonhole_iff.2 (by decide)),
    le_antisymm (minTreeSize_le_size (.mem List.mem_cons_self))
      (le_minTreeSize_of_forall fun d => ENat.natCast_le_natCast.2 d.size_pos), ?_⟩
  obtain ⟨d, -⟩ := Derivation.exists_size_le_pow_pigeonhole (m := 2) (n := 1) (by decide)
  exact minTreeSize_ne_top_iff.2 ⟨d⟩

end CslibFrontierTests.Logics.Propositional.Resolution.MinTreeSize
end
