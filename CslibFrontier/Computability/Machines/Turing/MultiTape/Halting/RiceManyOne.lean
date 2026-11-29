/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.SMN
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime

/-!
# Many-One Hardness Form of Rice's Theorem for Multi-Tape Turing Machines

For every nonempty proper subset `𝔸` of the class of recursively enumerable languages over
`List Bool`, either the halting problem or its complement many-one reduces to the index set of
multi-tape Turing machine descriptions whose accepted language belongs to `𝔸`. Undecidability of
every nontrivial semantic index set follows as an immediate corollary.

## Main definitions

* `Turing.MultiTapeTM.langOfDesc`: the language of binary words on which the multi-tape Turing
  machine described by a binary word `w` halts.
* `Turing.MultiTapeTM.REClass`: the class of recursively enumerable languages over `List Bool`.
* `Turing.MultiTapeTM.langPropertySet`: the index set `{w | langOfDesc w ∈ 𝔸}` for a language
  property `𝔸`.

## Main results

* `Turing.MultiTapeTM.empty_mem_REClass`, `Turing.MultiTapeTM.univ_mem_REClass`: both the
  empty language and the universal language are recursively enumerable.
* `Turing.MultiTapeTM.rice_manyOne`: every nonempty proper subset `𝔸` of `REClass` has either
  `haltingProblem` or `haltingProblemᶜ` mapping-reducible to `langPropertySet 𝔸`.
* `Turing.MultiTapeTM.rice_undecidable`: every nonempty proper subset `𝔸` of `REClass` has an
  undecidable index set `langPropertySet 𝔸`.
-/

public section

namespace Turing.MultiTapeTM

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- The language accepted (halted on) by the multi-tape Turing machine described by `w`. -/
def langOfDesc (w : List Bool) : Set (List Bool) :=
  {x | (decodeDesc w).Halts (x.map eBit)}

/-- Membership in `langOfDesc w`. -/
theorem mem_langOfDesc {w x : List Bool} :
    x ∈ langOfDesc w ↔ (decodeDesc w).Halts (x.map eBit) :=
  Iff.rfl

/-- The class of recursively enumerable languages over `List Bool`: languages accepted by some
encoded multi-tape Turing machine description. -/
def REClass : Set (Set (List Bool)) :=
  Set.range langOfDesc

/-- Membership in `REClass`. -/
theorem mem_REClass {L : Set (List Bool)} :
    L ∈ REClass ↔ ∃ w : List Bool, langOfDesc w = L :=
  Iff.rfl

/-- Every machine description accepts a language in `REClass`. -/
theorem langOfDesc_mem_REClass (w : List Bool) : langOfDesc w ∈ REClass :=
  ⟨w, rfl⟩

/-- The index set of machine descriptions whose accepted language belongs to `𝔸`. -/
def langPropertySet (𝔸 : Set (Set (List Bool))) : Set (List Bool) :=
  {w | langOfDesc w ∈ 𝔸}

/-- Membership in `langPropertySet 𝔸`. -/
theorem mem_langPropertySet {𝔸 : Set (Set (List Bool))} {w : List Bool} :
    w ∈ langPropertySet 𝔸 ↔ langOfDesc w ∈ 𝔸 :=
  Iff.rfl

section EmptyAndUniv

open Universal.Redirect

private def haltEverywhereDesc : Desc := ⟨0, 0, []⟩

private def loopEverywhereDesc : Desc :=
  ⟨0, 0, bitSyms.map fun i => (⟨0, i, []⟩, ⟨.zero, [], none, some 0⟩)⟩

private theorem halts_haltEverywhereDesc (x : List ℕ) : haltEverywhereDesc.Halts x :=
  ⟨1, rfl⟩

private theorem iterate_stepOut_loopEverywhereDesc (x : List Bool) (t : ℕ) :
    (stepOut loopEverywhereDesc (x.map eBit))^[t] (init loopEverywhereDesc, []) =
      (init loopEverywhereDesc, []) := by
  have he : ((⟨0, inputSymbol (x.map eBit) 1, []⟩, ⟨.zero, [], none, some 0⟩) : Key × Act) ∈
      loopEverywhereDesc.table :=
    List.mem_map.mpr ⟨_, inputSymbol_map_eBit_mem x 1, rfl⟩
  have hf := find?_eq_some_of_mem he fun e' he' _ => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp he'
    rfl
  exact Function.iterate_fixed
    (by rw [stepOut, step_of_find? (c := init loopEverywhereDesc) (q := 0) rfl hf]; rfl) t

private theorem not_halts_loopEverywhereDesc (x : List Bool) :
    ¬loopEverywhereDesc.Halts (x.map eBit) := fun ⟨t, ht⟩ => by
  simp only [simulate, iterate_stepOut_loopEverywhereDesc] at ht
  exact Bool.false_ne_true ht

/-- The empty language is recursively enumerable. -/
theorem empty_mem_REClass : (∅ : Set (List Bool)) ∈ REClass := by
  refine ⟨eDesc loopEverywhereDesc, Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
  rw [mem_langOfDesc, decodeDesc_eDesc] at hx
  exact not_halts_loopEverywhereDesc x hx

/-- The universal language `Set.univ` is recursively enumerable. -/
theorem univ_mem_REClass : (Set.univ : Set (List Bool)) ∈ REClass := by
  refine ⟨eDesc haltEverywhereDesc, Set.eq_univ_iff_forall.mpr fun x => ?_⟩
  rw [mem_langOfDesc, decodeDesc_eDesc]
  exact halts_haltEverywhereDesc _

end EmptyAndUniv

section ReductionConstruction

private abbrev SearchState := Option ((List Bool × List Bool) × List Bool × ℕ)

private abbrev encSearchState : SearchState ↪ List Bool :=
  encOption (encPair (encPair encBits encBits) (encPair encBits encUnary))

private def jointHaltStep (w₁ : List Bool) : SearchState → SearchState
  | none => none
  | some ((u, y), x, t) =>
    if (universal (decodeDesc u, y.map eBit, t)).2 &&
        (universal (decodeDesc w₁, x.map eBit, t)).2 then
      none
    else
      some ((u, y), x, t + 1)

private theorem computableInPolyTime_jointHaltStep (w₁ : List Bool) :
    ComputableInPolyTime (jointHaltStep w₁) encSearchState encSearchState := by
  have h1 : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool × ℕ =>
        (universal (decodeDesc p.1.1, p.1.2.map eBit, p.2.2)).2)
      (encPair (encPair encBits encBits) (encPair encBits encUnary)) encBool := by
    have hin : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool × ℕ =>
          (decodeDesc p.1.1, p.1.2.map eBit, p.2.2))
        (encPair (encPair encBits encBits) (encPair encBits encUnary)) eInUnary := by
      fun_prop
    exact (ComputableInPolyTime.snd (encList encUnary) encBool).comp
      (computableInPolyTime_universal.comp hin)
  have h2 : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool × ℕ =>
        (universal (decodeDesc w₁, p.2.1.map eBit, p.2.2)).2)
      (encPair (encPair encBits encBits) (encPair encBits encUnary)) encBool := by
    have hin : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool × ℕ =>
          (decodeDesc w₁, p.2.1.map eBit, p.2.2))
        (encPair (encPair encBits encBits) (encPair encBits encUnary)) eInUnary := by
      fun_prop
    exact (ComputableInPolyTime.snd (encList encUnary) encBool).comp
      (computableInPolyTime_universal.comp hin)
  have hcond : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool × ℕ =>
        (universal (decodeDesc p.1.1, p.1.2.map eBit, p.2.2)).2 &&
          (universal (decodeDesc w₁, p.2.1.map eBit, p.2.2)).2)
      (encPair (encPair encBits encBits) (encPair encBits encUnary)) encBool :=
    ComputableInPolyTime.bool_and' h1 h2
  have hnext : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool × ℕ =>
        some (p.1, p.2.1, p.2.2 + 1))
      (encPair (encPair encBits encBits) (encPair encBits encUnary)) encSearchState := by
    fun_prop
  have hsome : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool × ℕ =>
        if (universal (decodeDesc p.1.1, p.1.2.map eBit, p.2.2)).2 &&
            (universal (decodeDesc w₁, p.2.1.map eBit, p.2.2)).2 then
          (none : SearchState)
        else
          some (p.1, p.2.1, p.2.2 + 1))
      (encPair (encPair encBits encBits) (encPair encBits encUnary)) encSearchState :=
    ComputableInPolyTime.ite hcond (.const none) hnext
  let stepSome : SearchState → ((List Bool × List Bool) × List Bool × ℕ) → SearchState :=
    fun _ p =>
      if (universal (decodeDesc p.1.1, p.1.2.map eBit, p.2.2)).2 &&
          (universal (decodeDesc w₁, p.2.1.map eBit, p.2.2)).2 then
        none
      else
        some (p.1, p.2.1, p.2.2 + 1)
  have hsome' : ComputableInPolyTime
      (fun p : SearchState × ((List Bool × List Bool) × List Bool × ℕ) => stepSome p.1 p.2)
      (encPair encSearchState (encPair (encPair encBits encBits) (encPair encBits encUnary)))
      encSearchState :=
    hsome.comp (ComputableInPolyTime.snd encSearchState _)
  exact (ComputableInPolyTime.optionElimWithInput (body := stepSome)
    ComputableInPolyTime.id' (.const none) hsome').of_enc_eq fun s => by
      cases s <;> rfl

private theorem simulate_snd_mono {d : Desc} {x : List ℕ} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (h : (simulate d x t₁).2 = true) : (simulate d x t₂).2 = true := by
  have hsim : simulate d x t₁ = ((simulate d x t₁).1, true) := Prod.ext rfl h
  exact congrArg Prod.snd (simulate_eq_of_halted ht hsim)

private theorem iterate_jointHaltStep_of_not_done (w₁ u y x : List Bool) :
    ∀ n : ℕ,
      (∀ t < n,
        ((universal (decodeDesc u, y.map eBit, t)).2 &&
          (universal (decodeDesc w₁, x.map eBit, t)).2) = false) →
      (jointHaltStep w₁)^[n] (some ((u, y), x, 0)) = some ((u, y), x, n)
  | 0, _ => rfl
  | n + 1, h => by
    rw [Function.iterate_succ_apply',
      iterate_jointHaltStep_of_not_done w₁ u y x n (fun t ht => h t (Nat.lt_succ_of_lt ht))]
    have hn := h n (Nat.lt_succ_self n)
    simp [jointHaltStep, hn]

private theorem exists_jointHalt_reduction (w₁ : List Bool) :
    ∃ f : List Bool × List Bool → List Bool,
      IsComputable f (encPair encBits encBits) encBits ∧
      ∀ p : List Bool × List Bool,
        (p ∈ haltingProblem → langOfDesc (f p) = langOfDesc w₁) ∧
        (p ∉ haltingProblem → langOfDesc (f p) = ∅) := by
  let init : (List Bool × List Bool) × List Bool → SearchState := fun p => some (p.1, p.2, 0)
  have hinit : ComputableInPolyTime init
      (encPair (encPair encBits encBits) encBits) encSearchState := by
    unfold init
    fun_prop
  have hfin : ComputableInPolyTime (fun _ : SearchState => ([] : List Bool))
      encSearchState encBits := .const []
  obtain ⟨k, State, hfinState, tm, c, d, hterm, hdiv⟩ :=
    exists_partial_iterateWhile hinit (computableInPolyTime_jointHaltStep w₁) hfin
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let tmDesc : Desc := desc eS eBit tm
  let f : List Bool × List Bool → List Bool :=
    fun p => eDesc (hardwire tmDesc (frame (encPair encBits encBits p)))
  have hf_pt : ComputableInPolyTime f (encPair encBits encBits) encBits := by
    have hencP : ComputableInPolyTime (encPair encBits encBits)
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hcomp : ComputableInPolyTime
        (fun p : List Bool × List Bool => hardwire tmDesc (frame (encPair encBits encBits p)))
        (encPair encBits encBits) eDesc :=
      computableInPolyTime_hardwire.comp
        ((ComputableInPolyTime.const tmDesc).prod (ComputableInPolyTime.frame.comp hencP))
    exact (ComputableInPolyTime.of_eq (encIn := eDesc) (encOut := encBits) fun _ => rfl).comp hcomp
  refine ⟨f, hf_pt.isComputable, fun p => ?_⟩
  have htm_halts (x : List Bool) :
      tm.Halts (encPair (encPair encBits encBits) encBits (p, x)) ↔
        p ∈ haltingProblem ∧ x ∈ langOfDesc w₁ := by
    let P : ℕ → Prop := fun t =>
      ((universal (decodeDesc p.1, p.2.map eBit, t)).2 &&
        (universal (decodeDesc w₁, x.map eBit, t)).2) = true
    have hP_iff : (∃ t, P t) ↔ p ∈ haltingProblem ∧ x ∈ langOfDesc w₁ := by
      constructor
      · rintro ⟨t, ht⟩
        simp only [P, Bool.and_eq_true] at ht
        exact ⟨⟨t, ht.1⟩, ⟨t, ht.2⟩⟩
      · rintro ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
        refine ⟨max t₁ t₂, ?_⟩
        simp only [P, Bool.and_eq_true]
        exact ⟨simulate_snd_mono (le_max_left t₁ t₂) ht₁,
          simulate_snd_mono (le_max_right t₁ t₂) ht₂⟩
    rw [← hP_iff]
    by_cases hex : ∃ t, P t
    · classical
      let r := Nat.find hex
      have hr : P r := Nat.find_spec hex
      have hmin : ∀ t < r, ¬P t := fun t ht => Nat.find_min hex ht
      have hiter (n : ℕ) (hn : n ≤ r) :
          (jointHaltStep w₁)^[n] (init (p, x)) = some (p, x, n) :=
        iterate_jointHaltStep_of_not_done w₁ p.1 p.2 x n fun t ht =>
          Bool.eq_false_iff.mpr (hmin t (lt_of_lt_of_le ht hn))
      have hnil : encSearchState ((jointHaltStep w₁)^[r + 1] (init (p, x))) = [] := by
        rw [Function.iterate_succ_apply', hiter r le_rfl]
        simp only [P] at hr
        simp [jointHaltStep, hr, encSearchState]
      have hne : ∀ n < r, encSearchState ((jointHaltStep w₁)^[n + 1] (init (p, x))) ≠ [] := by
        intro n hn
        rw [hiter (n + 1) hn]
        simp [encSearchState]
      let l := (encSearchState (some (p, x, r))).length
      have hl : ∀ n ≤ r, (encSearchState ((jointHaltStep w₁)^[n] (init (p, x)))).length ≤ l := by
        intro n hn
        rw [hiter n hn]
        simp only [l, encSearchState, encOption_some, List.length_cons, length_encPair,
          encUnary_apply, List.length_replicate]
        omega
      have hcomp := hterm (p, x) r l hl hne hnil
      exact ⟨fun _ => hex, fun _ => hcomp.1.halts⟩
    · have hne : ∀ n, encSearchState ((jointHaltStep w₁)^[n + 1] (init (p, x))) ≠ [] := by
        intro n
        have hiter : (jointHaltStep w₁)^[n + 1] (init (p, x)) = some (p, x, n + 1) :=
          iterate_jointHaltStep_of_not_done w₁ p.1 p.2 x (n + 1) fun t _ =>
            Bool.eq_false_iff.mpr (fun ht => hex ⟨t, ht⟩)
        rw [hiter]
        simp [encSearchState]
      exact ⟨fun h => absurd h (hdiv (p, x) hne), fun h => absurd h hex⟩
  have hmem_iff (x : List Bool) :
      x ∈ langOfDesc (f p) ↔ p ∈ haltingProblem ∧ x ∈ langOfDesc w₁ := by
    rw [mem_langOfDesc]
    change (decodeDesc (eDesc (hardwire tmDesc (frame (encPair encBits encBits p))))).Halts
        (x.map eBit) ↔ _
    rw [decodeDesc_eDesc, Desc.halts_hardwire, Desc.halts_desc]
    have heq : frame (encPair encBits encBits p) ++ x =
        encPair (encPair encBits encBits) encBits (p, x) := rfl
    rw [heq, htm_halts x]
  exact ⟨fun hp => Set.ext fun x => by simp [hmem_iff, hp],
    fun hp => Set.ext fun x => by simp [hmem_iff, hp]⟩

end ReductionConstruction

/-- **Rice's Theorem (many-one hardness form)**: for every nonempty proper subset `𝔸` of `REClass`,
either the halting problem or its complement mapping-reduces to `{w | langOfDesc w ∈ 𝔸}`. -/
theorem rice_manyOne {𝔸 : Set (Set (List Bool))} (hsub : 𝔸 ⊆ REClass)
    (hne : 𝔸.Nonempty) (hprop : 𝔸 ≠ REClass) :
    MappingReducible (encPair encBits encBits) encBits haltingProblem (langPropertySet 𝔸) ∨
      MappingReducible (encPair encBits encBits) encBits haltingProblemᶜ (langPropertySet 𝔸) := by
  by_cases hempty : (∅ : Set (List Bool)) ∈ 𝔸
  · right
    have hdiff : (REClass \ 𝔸).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
      exact hprop (Set.Subset.antisymm hsub h)
    obtain ⟨L₀, hL₀_re, hL₀_not⟩ := hdiff
    obtain ⟨w₀, rfl⟩ := hL₀_re
    obtain ⟨f, hf, hred⟩ := exists_jointHalt_reduction w₀
    refine ⟨f, hf, fun p => ?_⟩
    rw [Set.mem_compl_iff, mem_langPropertySet]
    by_cases hp : p ∈ haltingProblem
    · rw [(hred p).1 hp]
      simp [hp, hL₀_not]
    · rw [(hred p).2 hp]
      simp [hp, hempty]
  · left
    obtain ⟨L₁, hL₁⟩ := hne
    obtain ⟨w₁, rfl⟩ := hsub hL₁
    obtain ⟨f, hf, hred⟩ := exists_jointHalt_reduction w₁
    refine ⟨f, hf, fun p => ?_⟩
    rw [mem_langPropertySet]
    by_cases hp : p ∈ haltingProblem
    · rw [(hred p).1 hp]
      simp [hp, hL₁]
    · rw [(hred p).2 hp]
      simp [hp, hempty]

/-- **Rice's Theorem (undecidability form)**: for every nonempty proper subset `𝔸` of `REClass`,
the index set `{w | langOfDesc w ∈ 𝔸}` is undecidable. -/
theorem rice_undecidable {𝔸 : Set (Set (List Bool))} (hsub : 𝔸 ⊆ REClass)
    (hne : 𝔸.Nonempty) (hprop : 𝔸 ≠ REClass) :
    ¬IsDecidable (langPropertySet 𝔸) encBits := by
  rcases rice_manyOne hsub hne hprop with h | h
  · exact h.not_isDecidable not_isDecidable_haltingProblem
  · refine h.not_isDecidable fun hdec => not_isDecidable_haltingProblem ?_
    obtain ⟨g, hg, hgc⟩ := hdec.exists_isComputable
    refine isDecidable_iff.mpr ⟨fun p => !g p,
      (ComputableInPolyTime.bool_not.isComputable).comp hg, fun p => ?_⟩
    have hp := hgc p
    rw [Set.mem_compl_iff] at hp
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ← hp, not_not]

end Turing.MultiTapeTM
