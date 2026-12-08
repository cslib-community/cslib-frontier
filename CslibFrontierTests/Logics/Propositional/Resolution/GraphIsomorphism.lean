/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Resolution.GraphIsomorphism

/-!
# Tests for resolution width and size lower bounds on graph isomorphism

Concrete small-`n` satisfiable (`K_3 ≃g K_3`) and unsatisfiable (`K_3` vs `P_3` with an explicit
width-`3` resolution refutation) witnesses, and a concrete non-vacuity check on
`torusColoredIsoCNF 21` (`maxClauseWidth ≤ 8 < 9 < 10 ≤ width_lb`).
-/

set_option linter.privateModule false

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
