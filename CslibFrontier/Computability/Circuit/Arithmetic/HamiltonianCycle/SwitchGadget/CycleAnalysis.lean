/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle.SwitchGadget.Graph
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Chain

/-!
# Structural Analysis of Valid Hamiltonian Cycles in the Switch-Gadget Graph

This module proves the converse (uniqueness and active-path extraction) half of the exact
bijection between valid Hamiltonian cycles of `GatedDAG.hcMatrix G` and active pairs `(α, S)` of a
Boolean assignment `α : Fin m → Bool` and an active internal-vertex set `S : Finset (Fin k)`.

Every valid Hamiltonian cycle `σ` is analyzed through local 3-vertex XOR switch forcing:

1. Each internal equality coupler `(eqSw1 i, eqSw2 i)` is forced into either active Mode A
   (master chain bypasses `dagIn i → dagOut i`) or inactive Mode B (master chain absorbs
   `dagIn i → dagOut i`).
2. Each gated-edge switch `varSw r l` is forced into one of three modes (Forward DAG edge,
   Reverse L→R spine detour, or Reverse R→L spine detour), ruling out `2`- and `4`-cycles using
   `|HCVertex| ≥ 11`.
3. Each variable diamond `r` forces consistent spine orientation according to `extractAssign G σ r`,
   disabling every `r`-gated DAG edge when `extractAssign G σ r = false`.
4. The active DAG edges form an injective order-preserving chain on
   `G.chainNodes (extractActive G σ)`, which forces
   `G.IsActivePath (extractAssign G σ) (extractActive G σ)` and determines `σ` uniquely.

## Main results

* `Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget.validCycle_isActivePath`: every valid
  Hamiltonian cycle extracts an active `src → snk` path of `G`.
* `Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget.validCycle_eq_of_extract_eq`: two valid
  Hamiltonian cycles with the same extracted assignment and active set are equal.

## Implementation notes

* The multi-equation switch and diamond dichotomies (`EqCouplerActive`, `EqCouplerInactive`,
  `VarSwForward`, `VarSwRevLR`, `VarSwRevRL`, `VarDiamondTrue`, `VarDiamondFalse`) are modeled as
  private `Prop`-valued structures with named fields rather than nested conjunctions.
* `hcInSpec` matches directly on the 3 switch ports (`⟨0, _⟩`, `⟨1, _⟩`, `⟨2, _⟩`), so every
  port-specific in-edge lemma is a one-line specialization of `hcAllow_hcInSpec`.
* All local forcing lemmas and the deterministic successor map `nextV` stay private; only the two
  high-level extraction and uniqueness theorems are exported to the umbrella module.

## References

* [L. G. Valiant, *Completeness classes in algebra*][Valiant1979Algebra]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000],
  Chapter 2
-/

public section

namespace Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget

open Finset Equiv

universe u

/-! ### 1. General Hamiltonian-Cycle and 3-Node XOR Switch Lemmas -/

section CyclePrimitives

variable {V : Type*}

private theorem exists_enter_of_isCycleOn [Finite V] {σ : Perm V}
    (hσ : σ.IsCycleOn Set.univ) {T : Set V} {a b : V} (ha : a ∈ T) (hb : b ∉ T) :
    ∃ x ∉ T, σ x ∈ T := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hc : σ.IsCycleOn ((univ : Finset V) : Set V) := (Finset.coe_univ (α := V)).symm ▸ hσ
  obtain ⟨t₀, _, ht₀⟩ := hc.exists_pow_eq (mem_univ b) (mem_univ a)
  have hex : ∃ t : ℕ, (σ ^ t) b ∈ T := ⟨t₀, ht₀.symm ▸ ha⟩
  set t := Nat.find hex
  have ht_mem : (σ ^ t) b ∈ T := Nat.find_spec hex
  have ht_pos : 0 < t := Nat.pos_of_ne_zero fun ht0 =>
    hb (by simpa only [ht0, pow_zero, Perm.one_apply] using ht_mem)
  refine ⟨(σ ^ (t - 1)) b, Nat.find_min hex (by omega), ?_⟩
  rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel ht_pos]
  exact ht_mem

private theorem pow_ne_self_of_isCycleOn [Fintype V] {σ : Perm V}
    (hσ : σ.IsCycleOn Set.univ) {d : ℕ} (hd0 : 0 < d) (hd : d < Fintype.card V) (x : V) :
    (σ ^ d) x ≠ x := by
  intro hfix
  have hc : σ.IsCycleOn ((univ : Finset V) : Set V) := (Finset.coe_univ (α := V)).symm ▸ hσ
  have hdvd := (hc.pow_apply_eq (mem_univ x) (n := d)).1 hfix
  have hle := Nat.le_of_dvd hd0 hdvd
  rw [Finset.card_univ] at hle
  omega

private theorem xorSwitch3 [Fintype V] {σ : Perm V}
    (hσ : σ.IsCycleOn Set.univ) (hcard : 3 ≤ Fintype.card V)
    {a b c : V} (hac : a ≠ c)
    (hout : σ b = a ∨ σ b = c)
    (hin : ∀ x, σ x = b → x = a ∨ x = c) :
    (σ b = c ∧ σ a = b ∧ σ c ≠ b ∧ ∀ x, σ x = a → x ≠ b) ∨
    (σ b = a ∧ σ c = b ∧ σ a ≠ b ∧ ∀ x, σ x = c → x ≠ b) := by
  have hno2 : (σ ^ 2) b ≠ b := pow_ne_self_of_isCycleOn hσ (by omega) (by omega) b
  have hinv_apply : σ (σ⁻¹ b) = b := σ.apply_symm_apply b
  have hpre : σ⁻¹ b = a ∨ σ⁻¹ b = c := hin (σ⁻¹ b) hinv_apply
  rcases hout with hba | hbc'
  · right
    have hinv_ne : σ⁻¹ b ≠ a := fun h => hno2 (by
      rw [sq, Perm.mul_apply, hba, ← h, hinv_apply])
    have hinv_c : σ⁻¹ b = c := hpre.resolve_left hinv_ne
    have hcb : σ c = b := by
      rw [← hinv_c, hinv_apply]
    refine ⟨hba, hcb, fun h => hac (σ.injective (h.trans hcb.symm)), fun x hx hb => ?_⟩
    subst hb
    exact hac (hba.symm.trans hx)
  · left
    have hinv_ne : σ⁻¹ b ≠ c := fun h => hno2 (by
      rw [sq, Perm.mul_apply, hbc', ← h, hinv_apply])
    have hinv_a : σ⁻¹ b = a := hpre.resolve_right hinv_ne
    have hab' : σ a = b := by
      rw [← hinv_a, hinv_apply]
    refine ⟨hbc', hab', fun h => hac (σ.injective (hab'.trans h.symm)), fun x hx hb => ?_⟩
    subst hb
    exact hac (hx.symm.trans hbc')

end CyclePrimitives

/-! ### 2. Edge Support and In-Edge Classification -/

section CycleAnalysis

variable {K : Type u} {n m k : ℕ} (G : GatedDAG K n m k)

private theorem isSome_ite_none {α : Type*} {P : Prop} [Decidable P] {w : α} :
    (if P then some w else none).isSome = true ↔ P := by
  split_ifs with h <;> simp [h]

private theorem gatedEdge_lt (r : Fin m) (l : Fin (segCount G r)) :
    (gatedEdge G r l).1.val < (gatedEdge G r l).2.val := by
  obtain ⟨wt, h⟩ := gatedEdge_spec G r l
  exact G.acyclic _ _ (by
    rw [h]
    rfl)

private theorem eleven_le_card_hcVertex :
    11 ≤ Fintype.card (HCVertex k m (segCount G)) := by
  rw [card_hcVertex]
  have := G.pos
  omega

private theorem dagSrcV_inj_of_le {u₁ u₂ : Fin (k + 2)} (hu₁ : u₁.val ≤ k) (hu₂ : u₂.val ≤ k)
    (h : dagSrcV (sc := segCount G) u₁ = dagSrcV (sc := segCount G) u₂) : u₁ = u₂ := by
  dsimp only [dagSrcV] at h
  by_cases h1 : u₁.val = 0 <;> by_cases h2 : u₂.val = 0
  · exact Fin.ext (h1.trans h2.symm)
  · rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left hu₂] at h
    cases h
  · rw [dite_eq_right h1, dite_eq_left hu₁, dite_eq_left h2] at h
    cases h
  · rw [dite_eq_right h1, dite_eq_left hu₁, dite_eq_right h2, dite_eq_left hu₂] at h
    have hv := congrArg Fin.val (HCVertex.dagOut.inj h)
    dsimp only at hv
    exact Fin.ext (by omega)

private theorem dagSrcV_ne_varSw (u : Fin (k + 2)) (r : Fin m) (l : Fin (segCount G r))
    (p : Fin 3) : dagSrcV (sc := segCount G) u ≠ .varSw r l p := by
  dsimp only [dagSrcV]
  split_ifs <;> intro h <;> cases h

private theorem dagDstV_ne_varSw (v : Fin (k + 2)) (r : Fin m) (l : Fin (segCount G r))
    (p : Fin 3) : dagDstV (sc := segCount G) v ≠ .varSw r l p := by
  dsimp only [dagDstV]
  split_ifs <;> intro h <;> cases h

variable [Zero K] [One K]

private theorem hcAllow_snk {y} (h : hcAllow G .snk y) : y = afterSnk G.pos :=
  isSome_ite_none.1 h

private theorem hcAllow_dagIn {i y} (h : hcAllow G (.dagIn i) y) : y = .dagOut i :=
  isSome_ite_none.1 h

private theorem hcAllow_master {i y} (h : hcAllow G (.master i) y) :
    y = .eqSw1 i 0 ∨ y = .eqSw1 i 2 :=
  isSome_ite_none.1 h

private theorem hcAllow_eqSw1_0 {i y} (h : hcAllow G (.eqSw1 i 0) y) :
    y = .eqSw1 i 1 ∨ y = .eqSw2 i 2 :=
  isSome_ite_none.1 h

private theorem hcAllow_eqSw1_1 {i y} (h : hcAllow G (.eqSw1 i 1) y) :
    y = .eqSw1 i 0 ∨ y = .eqSw1 i 2 :=
  isSome_ite_none.1 h

private theorem hcAllow_eqSw1_2 {i y} (h : hcAllow G (.eqSw1 i 2) y) :
    y = .eqSw1 i 1 ∨ y = .dagIn i :=
  isSome_ite_none.1 h

private theorem hcAllow_eqSw2_0 {i y} (h : hcAllow G (.eqSw2 i 0) y) :
    y = .eqSw2 i 1 ∨ y = nextMaster i :=
  isSome_ite_none.1 h

private theorem hcAllow_eqSw2_1 {i y} (h : hcAllow G (.eqSw2 i 1) y) :
    y = .eqSw2 i 0 ∨ y = .eqSw2 i 2 :=
  isSome_ite_none.1 h

private theorem hcAllow_eqSw2_2 {i y} (h : hcAllow G (.eqSw2 i 2) y) :
    y = .eqSw2 i 1 ∨ y = nextMaster i :=
  isSome_ite_none.1 h

private theorem hcAllow_varTop {r y} (h : hcAllow G (.varTop r) y) :
    y = .varSpine r 0 ∨ y = .varSpine r (spineLast r) :=
  isSome_ite_none.1 h

private theorem hcAllow_varSw_0 {r l y} (h : hcAllow G (.varSw r l 0) y) :
    y = .varSw r l 1 ∨
      y = .varSpine r (spineLeft l) ∨
      y = .varSpine r (spineRight l) :=
  isSome_ite_none.1 h

private theorem hcAllow_varSw_1 {r l y} (h : hcAllow G (.varSw r l 1) y) :
    y = .varSw r l 0 ∨ y = .varSw r l 2 :=
  isSome_ite_none.1 h

private theorem hcAllow_varSw_2 {r l y} (h : hcAllow G (.varSw r l 2) y) :
    y = .varSw r l 1 ∨ y = dagDstV (gatedEdge G r l).2 :=
  isSome_ite_none.1 h

omit [Zero K] [One K] in
private def hcInSpec (x : HCVertex k m (segCount G)) : HCVertex k m (segCount G) → Prop
  | .eqSw1 i ⟨0, _⟩ => x = .master i ∨ x = .eqSw1 i 1
  | .eqSw1 i ⟨1, _⟩ => x = .eqSw1 i 0 ∨ x = .eqSw1 i 2
  | .eqSw1 i ⟨2, _⟩ => x = .master i ∨ x = .eqSw1 i 1
  | .eqSw2 i ⟨0, _⟩ => x = .dagOut i ∨ x = .eqSw2 i 1
  | .eqSw2 i ⟨1, _⟩ => x = .eqSw2 i 0 ∨ x = .eqSw2 i 2
  | .eqSw2 i ⟨2, _⟩ => x = .eqSw1 i 0 ∨ x = .eqSw2 i 1
  | .varSw r l ⟨0, _⟩ => x = dagSrcV (gatedEdge G r l).1 ∨ x = .varSw r l 1
  | .varSw r l ⟨1, _⟩ => x = .varSw r l 0 ∨ x = .varSw r l 2
  | .varSw r l ⟨2, _⟩ =>
    x = .varSw r l 1 ∨ x = .varSpine r (spineLeft l) ∨ x = .varSpine r (spineRight l)
  | .varSpine r j =>
    (x = .varTop r ∧ (j = 0 ∨ j = spineLast r)) ∨
    (segCount G r = 0 ∧
      ((j = spineLast r ∧ x = .varSpine r 0) ∨ (j = 0 ∧ x = .varSpine r (spineLast r)))) ∨
    (0 < segCount G r ∧
      ((∃ j' : Fin (max 1 (segCount G r) + 1), x = .varSpine r j' ∧ j'.val + 1 = j.val) ∨
       (∃ l : Fin (segCount G r), x = .varSw r l 0 ∧ (l.val = j.val ∨ l.val + 1 = j.val))))
  | _ => True

omit [Zero K] [One K] in
private theorem hcInSpec_nextMaster (x : HCVertex k m (segCount G)) (j : Fin k) :
    hcInSpec G x (nextMaster j) := by
  dsimp only [nextMaster]
  split_ifs <;> trivial

private theorem hcAllow_hcInSpec {x y : HCVertex k m (segCount G)} (h : hcAllow G x y) :
    hcInSpec G x y := by
  -- Dispatch on the source vertex `x` and verify every allowed outgoing target `y`.
  cases x with
  | src =>
    cases y with
    | dagIn _ => trivial
    | varSw r l p =>
      rcases isSome_ite_none.1 h with ⟨rfl, hsrc⟩
      exact Or.inl (by rw [hsrc, dagSrcV_src])
    | _ => cases h
  | snk =>
    rw [hcAllow_snk G h]
    dsimp only [afterSnk]
    split_ifs <;> trivial
  | dagIn j =>
    rw [hcAllow_dagIn G h]
    trivial
  | dagOut j =>
    cases y with
    | eqSw2 i p =>
      rcases isSome_ite_none.1 h with ⟨rfl, rfl⟩
      exact Or.inl rfl
    | dagIn _ | snk => trivial
    | varSw r l p =>
      rcases isSome_ite_none.1 h with ⟨rfl, hint⟩
      exact Or.inl (by rw [hint, dagSrcV_internal])
    | _ => cases h
  | master j =>
    rcases hcAllow_master G h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  | eqSw1 j q =>
    -- Equality coupler switch 1 outgoing edges.
    fin_cases q
    · rcases hcAllow_eqSw1_0 G h with rfl | rfl <;> exact Or.inl rfl
    · rcases hcAllow_eqSw1_1 G h with rfl | rfl <;> exact Or.inr rfl
    · rcases hcAllow_eqSw1_2 G h with rfl | rfl
      · exact Or.inr rfl
      · trivial
  | eqSw2 j q =>
    -- Equality coupler switch 2 outgoing edges.
    fin_cases q
    · exact (hcAllow_eqSw2_0 G h).elim (fun h' => h' ▸ Or.inl rfl)
        (fun h' => h' ▸ hcInSpec_nextMaster G _ j)
    · exact (hcAllow_eqSw2_1 G h).elim (fun h' => h' ▸ Or.inr rfl) (fun h' => h' ▸ Or.inr rfl)
    · exact (hcAllow_eqSw2_2 G h).elim (fun h' => h' ▸ Or.inr rfl)
        (fun h' => h' ▸ hcInSpec_nextMaster G _ j)
  | varTop r =>
    rcases hcAllow_varTop G h with rfl | rfl
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
  | varSpine r' j' =>
    -- Variable diamond spine edges: exit to `varBot`, empty-diamond bridge, or segment steps.
    dsimp only [hcAllow, hcEdgeLabel] at h
    by_cases h1 : y = varBot G.pos r' ∧ (j' = 0 ∨ j' = spineLast r')
    · rw [h1.1]
      dsimp only [varBot]
      split_ifs <;> trivial
    · rw [ite_eq_right h1] at h
      by_cases h2 : segCount G r' = 0
      · rw [ite_eq_left h2] at h
        rcases isSome_ite_none.1 h with ⟨hj0, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨h2, Or.inl ⟨rfl, congrArg (HCVertex.varSpine r') (Fin.ext hj0)⟩⟩)
        · exact Or.inr (Or.inl ⟨h2, Or.inr ⟨rfl, rfl⟩⟩)
      · rw [ite_eq_right h2] at h
        cases y with
        | varSpine r j =>
          rcases isSome_ite_none.1 h with ⟨rfl, hsucc⟩
          exact Or.inr (Or.inr ⟨Nat.pos_of_ne_zero h2, Or.inl ⟨j', rfl, hsucc⟩⟩)
        | varSw r l p =>
          rcases isSome_ite_none.1 h with ⟨rfl, rfl, hj | hj⟩
          · exact Or.inr (Or.inl (congrArg (HCVertex.varSpine r) (Fin.ext hj.symm)))
          · exact Or.inr (Or.inr (congrArg (HCVertex.varSpine r) (Fin.ext hj.symm)))
        | _ => cases h
  | varSw r' l' q =>
    -- Gated-edge switch outgoing edges.
    fin_cases q
    · rcases hcAllow_varSw_0 G h with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨Nat.zero_lt_of_lt l'.isLt, Or.inr ⟨l', rfl, Or.inl rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨Nat.zero_lt_of_lt l'.isLt, Or.inr ⟨l', rfl, Or.inr rfl⟩⟩)
    · rcases hcAllow_varSw_1 G h with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rcases hcAllow_varSw_2 G h with rfl | rfl
      · exact Or.inr rfl
      · dsimp only [dagDstV]
        split_ifs <;> trivial

private theorem hcAllow_in_eqSw1_0 {x} {i : Fin k} (h : hcAllow G x (.eqSw1 i 0)) :
    x = .master i ∨ x = .eqSw1 i 1 := hcAllow_hcInSpec G h

private theorem hcAllow_in_eqSw1_1 {x} {i : Fin k} (h : hcAllow G x (.eqSw1 i 1)) :
    x = .eqSw1 i 0 ∨ x = .eqSw1 i 2 := hcAllow_hcInSpec G h

private theorem hcAllow_in_eqSw1_2 {x} {i : Fin k} (h : hcAllow G x (.eqSw1 i 2)) :
    x = .master i ∨ x = .eqSw1 i 1 := hcAllow_hcInSpec G h

private theorem hcAllow_in_eqSw2_0 {x} {i : Fin k} (h : hcAllow G x (.eqSw2 i 0)) :
    x = .dagOut i ∨ x = .eqSw2 i 1 := hcAllow_hcInSpec G h

private theorem hcAllow_in_eqSw2_1 {x} {i : Fin k} (h : hcAllow G x (.eqSw2 i 1)) :
    x = .eqSw2 i 0 ∨ x = .eqSw2 i 2 := hcAllow_hcInSpec G h

private theorem hcAllow_in_eqSw2_2 {x} {i : Fin k} (h : hcAllow G x (.eqSw2 i 2)) :
    x = .eqSw1 i 0 ∨ x = .eqSw2 i 1 := hcAllow_hcInSpec G h

private theorem hcAllow_in_varSw_0 {x} {r : Fin m} {l : Fin (segCount G r)}
    (h : hcAllow G x (.varSw r l 0)) :
    x = dagSrcV (gatedEdge G r l).1 ∨ x = .varSw r l 1 := hcAllow_hcInSpec G h

private theorem hcAllow_in_varSw_1 {x} {r : Fin m} {l : Fin (segCount G r)}
    (h : hcAllow G x (.varSw r l 1)) :
    x = .varSw r l 0 ∨ x = .varSw r l 2 := hcAllow_hcInSpec G h

private theorem hcAllow_in_varSw_2 {x} {r : Fin m} {l : Fin (segCount G r)}
    (h : hcAllow G x (.varSw r l 2)) :
    x = .varSw r l 1 ∨ x = .varSpine r (spineLeft l) ∨ x = .varSpine r (spineRight l) :=
  hcAllow_hcInSpec G h

private theorem hcAllow_in_varSpine {x} {r : Fin m} {j : Fin (max 1 (segCount G r) + 1)}
    (h : hcAllow G x (.varSpine r j)) :
    (x = .varTop r ∧ (j = 0 ∨ j = spineLast r)) ∨
    (segCount G r = 0 ∧
      ((j = spineLast r ∧ x = .varSpine r 0) ∨ (j = 0 ∧ x = .varSpine r (spineLast r)))) ∨
    (0 < segCount G r ∧
      ((∃ j' : Fin (max 1 (segCount G r) + 1), x = .varSpine r j' ∧ j'.val + 1 = j.val) ∨
       (∃ l : Fin (segCount G r), x = .varSw r l 0 ∧ (l.val = j.val ∨ l.val + 1 = j.val)))) :=
  hcAllow_hcInSpec G h

/-! ### 3. Equality-Coupler and Variable-Switch Mode Dichotomies -/

omit [Zero K] [One K] in
/-- Mode A (active internal vertex `i`): the master chain traverses
`master i → eqSw1 i 2 → 1 → 0 → eqSw2 i 2 → 1 → 0 → nextMaster i`, leaving `dagIn i → dagOut i`
available for the DAG path. -/
private structure EqCouplerActive (σ : Perm (HCVertex k m (segCount G))) (i : Fin k) : Prop where
  eqSw1_mid : σ (.eqSw1 i 1) = .eqSw1 i 0
  master_eq : σ (.master i) = .eqSw1 i 2
  eqSw1_two : σ (.eqSw1 i 2) = .eqSw1 i 1
  eqSw1_zero : σ (.eqSw1 i 0) = .eqSw2 i 2
  eqSw2_two : σ (.eqSw2 i 2) = .eqSw2 i 1
  eqSw2_mid : σ (.eqSw2 i 1) = .eqSw2 i 0
  eqSw2_zero : σ (.eqSw2 i 0) = nextMaster i
  dagIn_eq : σ (.dagIn i) = .dagOut i
  dagOut_ne_eqSw2 : σ (.dagOut i) ≠ .eqSw2 i 0
  pre_dagIn_ne : ∀ x, σ x = .dagIn i → x ≠ .eqSw1 i 2

omit [Zero K] [One K] in
/-- Mode B (inactive internal vertex `i`): the master chain absorbs `dagIn i → dagOut i` via
`master i → eqSw1 i 0 → 1 → 2 → dagIn i → dagOut i → eqSw2 i 0 → 1 → 2 → nextMaster i`. -/
private structure EqCouplerInactive (σ : Perm (HCVertex k m (segCount G))) (i : Fin k) : Prop where
  eqSw1_mid : σ (.eqSw1 i 1) = .eqSw1 i 2
  master_eq : σ (.master i) = .eqSw1 i 0
  eqSw1_zero : σ (.eqSw1 i 0) = .eqSw1 i 1
  eqSw1_two : σ (.eqSw1 i 2) = .dagIn i
  dagIn_eq : σ (.dagIn i) = .dagOut i
  dagOut_eq : σ (.dagOut i) = .eqSw2 i 0
  eqSw2_zero : σ (.eqSw2 i 0) = .eqSw2 i 1
  eqSw2_mid : σ (.eqSw2 i 1) = .eqSw2 i 2
  eqSw2_two : σ (.eqSw2 i 2) = nextMaster i

/-- Mode A / Mode B dichotomy for the equality coupler at internal vertex `i : Fin k`. -/
private theorem eqCoupler_cases {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    (i : Fin k) : EqCouplerActive G σ i ∨ EqCouplerInactive G σ i := by
  have hcard : 3 ≤ Fintype.card (HCVertex k m (segCount G)) :=
    (by omega : 3 ≤ 11).trans (eleven_le_card_hcVertex G)
  have hdagIn : σ (.dagIn i) = .dagOut i := hcAllow_dagIn G (hv.allow (.dagIn i))
  have hpre_of_or : ∀ {u v w : HCVertex k m (segCount G)},
      (∀ x, hcAllow G x v → x = u ∨ x = w) → (∀ x, σ x = v → x ≠ w) → σ u = v :=
    fun {u v w} hall hne => by
      have hallow := hv.allow (σ.symm v)
      rw [σ.apply_symm_apply] at hallow
      rcases hall (σ.symm v) hallow with hu | hw
      · rw [← hu, σ.apply_symm_apply]
      · exact absurd hw (hne _ (σ.apply_symm_apply _))
  -- Apply the 3-vertex XOR switch lemma to both switches and couple their orientations.
  have hsw1 := xorSwitch3 hv.isCycle hcard (a := .eqSw1 i 0) (b := .eqSw1 i 1) (c := .eqSw1 i 2)
    (fun h => by cases h) (hcAllow_eqSw1_1 G (hv.allow (.eqSw1 i 1)))
    (fun x hx => hcAllow_in_eqSw1_1 G (hx ▸ hv.allow x))
  have hsw2 := xorSwitch3 hv.isCycle hcard (a := .eqSw2 i 0) (b := .eqSw2 i 1) (c := .eqSw2 i 2)
    (fun h => by cases h) (hcAllow_eqSw2_1 G (hv.allow (.eqSw2 i 1)))
    (fun x hx => hcAllow_in_eqSw2_1 G (hx ▸ hv.allow x))
  rcases hsw1 with ⟨h1b, h1a, h1c_ne, h1a_in⟩ | ⟨h1b, h1c, h1a_ne, h1c_in⟩
  · right
    have h1c_dag := (hcAllow_eqSw1_2 G (hv.allow (.eqSw1 i 2))).resolve_left h1c_ne
    have h1a_pre := hpre_of_or (fun _ => hcAllow_in_eqSw1_0 G) h1a_in
    rcases hsw2 with ⟨h2b, h2a, h2c_ne, h2a_in⟩ | ⟨_, _, _, h2c_in⟩
    · exact
        { eqSw1_mid := h1b
          master_eq := h1a_pre
          eqSw1_zero := h1a
          eqSw1_two := h1c_dag
          dagIn_eq := hdagIn
          dagOut_eq := hpre_of_or (fun _ => hcAllow_in_eqSw2_0 G) h2a_in
          eqSw2_zero := h2a
          eqSw2_mid := h2b
          eqSw2_two := (hcAllow_eqSw2_2 G (hv.allow (.eqSw2 i 2))).resolve_left h2c_ne }
    · have heq := hpre_of_or (fun _ => hcAllow_in_eqSw2_2 G) h2c_in
      rw [h1a] at heq
      cases heq
  · left
    have h1a_sw2 := (hcAllow_eqSw1_0 G (hv.allow (.eqSw1 i 0))).resolve_left h1a_ne
    have h1c_pre := hpre_of_or (fun _ => hcAllow_in_eqSw1_2 G) h1c_in
    rcases hsw2 with ⟨h2b, _, _, _⟩ | ⟨h2b, h2c, h2a_ne, _⟩
    · exact absurd (σ.injective (h1a_sw2.trans h2b.symm)) (fun h => by cases h)
    · exact
        { eqSw1_mid := h1b
          master_eq := h1c_pre
          eqSw1_two := h1c
          eqSw1_zero := h1a_sw2
          eqSw2_two := h2c
          eqSw2_mid := h2b
          eqSw2_zero := (hcAllow_eqSw2_0 G (hv.allow (.eqSw2 i 0))).resolve_left h2a_ne
          dagIn_eq := hdagIn
          dagOut_ne_eqSw2 := fun hd => by
            have h := σ.injective (hd.trans h2b.symm)
            cases h
          pre_dagIn_ne := fun x hx hx2 => by
            subst hx2
            rw [h1c] at hx
            cases hx }

private theorem eqCoupler_of_mem_extractActive {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) {i : Fin k} (hi : i ∈ extractActive G σ) :
    EqCouplerActive G σ i :=
  (eqCoupler_cases G hv i).resolve_right fun hB => by
    cases (Finset.mem_filter.1 hi).2.symm.trans hB.eqSw1_mid

private theorem eqCoupler_of_not_mem_extractActive {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) {i : Fin k} (hi : i ∉ extractActive G σ) :
    EqCouplerInactive G σ i :=
  (eqCoupler_cases G hv i).resolve_left fun hA =>
    hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hA.eqSw1_mid⟩)

section SwitchModes

omit [Zero K] [One K]

variable (σ : Perm (HCVertex k m (segCount G)))

/-- Forward (DAG-edge) traversal of gated-edge switch `varSw r l`:
`dagSrcV u → varSw r l 0 → varSw r l 1 → varSw r l 2 → dagDstV v`. -/
private structure VarSwForward (r : Fin m) (l : Fin (segCount G r)) : Prop where
  mid_eq : σ (.varSw r l 1) = .varSw r l 2
  src_eq : σ (dagSrcV (gatedEdge G r l).1) = .varSw r l 0
  zero_eq : σ (.varSw r l 0) = .varSw r l 1
  two_eq : σ (.varSw r l 2) = dagDstV (gatedEdge G r l).2

/-- Reverse left-to-right spine detour through `varSw r l`:
`varSpine r (spineLeft l) → varSw r l 2 → 1 → 0 → varSpine r (spineRight l)`. -/
private structure VarSwRevLR (r : Fin m) (l : Fin (segCount G r)) : Prop where
  mid_eq : σ (.varSw r l 1) = .varSw r l 0
  two_eq : σ (.varSw r l 2) = .varSw r l 1
  spine_enter : σ (.varSpine r (spineLeft l)) = .varSw r l 2
  zero_exit : σ (.varSw r l 0) = .varSpine r (spineRight l)

/-- Reverse right-to-left spine detour through `varSw r l`:
`varSpine r (spineRight l) → varSw r l 2 → 1 → 0 → varSpine r (spineLeft l)`. -/
private structure VarSwRevRL (r : Fin m) (l : Fin (segCount G r)) : Prop where
  mid_eq : σ (.varSw r l 1) = .varSw r l 0
  two_eq : σ (.varSw r l 2) = .varSw r l 1
  spine_enter : σ (.varSpine r (spineRight l)) = .varSw r l 2
  zero_exit : σ (.varSw r l 0) = .varSpine r (spineLeft l)

end SwitchModes

/-- 3-way dichotomy for each gated-edge switch `varSw r l`: Forward (DAG edge), Reverse L→R,
or Reverse R→L (4-cycles ruled out since `|V| ≥ 11`). -/
private theorem varSw_cases {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    (r : Fin m) (l : Fin (segCount G r)) :
    VarSwForward G σ r l ∨ VarSwRevLR G σ r l ∨ VarSwRevRL G σ r l := by
  have hcard11 := eleven_le_card_hcVertex G
  have hsw := xorSwitch3 hv.isCycle (by omega)
    (a := .varSw r l 0) (b := .varSw r l 1) (c := .varSw r l 2)
    (fun h => by cases h) (hcAllow_varSw_1 G (hv.allow (.varSw r l 1)))
    (fun x hx => hcAllow_in_varSw_1 G (hx ▸ hv.allow x))
  rcases hsw with ⟨hb, ha, hc_ne, ha_in⟩ | ⟨hb, hc, ha_ne, hc_in⟩
  · -- Forward mode: `0 → 1 → 2` traverses the gated DAG edge.
    left
    have hc_dst : σ (.varSw r l 2) = dagDstV (gatedEdge G r l).2 :=
      (hcAllow_varSw_2 G (hv.allow (.varSw r l 2))).resolve_left hc_ne
    have ha_src : σ (dagSrcV (gatedEdge G r l).1) = .varSw r l 0 := by
      rcases hcAllow_in_varSw_0 G (σ.apply_symm_apply (.varSw r l 0) ▸ hv.allow _) with hsrc | h1
      · rw [← hsrc, σ.apply_symm_apply]
      · exact absurd h1 (ha_in _ (σ.apply_symm_apply _))
    exact ⟨hb, ha_src, ha, hc_dst⟩
  · -- Reverse mode: `2 → 1 → 0` connects distinct spine endpoints (4-cycles forbidden).
    have ha_out : σ (.varSw r l 0) = .varSpine r (spineLeft l) ∨
        σ (.varSw r l 0) = .varSpine r (spineRight l) :=
      (hcAllow_varSw_0 G (hv.allow (.varSw r l 0))).resolve_left ha_ne
    have hc_pre : σ (.varSpine r (spineLeft l)) = .varSw r l 2 ∨
        σ (.varSpine r (spineRight l)) = .varSw r l 2 := by
      rcases hcAllow_in_varSw_2 G (σ.apply_symm_apply (.varSw r l 2) ▸ hv.allow _) with
        h1 | hs0 | hs1
      · exact absurd h1 (hc_in _ (σ.apply_symm_apply _))
      · exact Or.inl (by rw [← hs0, σ.apply_symm_apply])
      · exact Or.inr (by rw [← hs1, σ.apply_symm_apply])
    have hno4 := pow_ne_self_of_isCycleOn hv.isCycle (d := 4) (by omega) (by omega) (.varSw r l 2)
    rcases hc_pre with h0 | h1
    · rcases ha_out with ho0 | ho1
      · exfalso
        apply hno4
        simp only [pow_succ', pow_zero, mul_one, Perm.mul_apply, hc, hb, ho0, h0]
      · exact Or.inr (Or.inl ⟨hb, hc, h0, ho1⟩)
    · rcases ha_out with ho0 | ho1
      · exact Or.inr (Or.inr ⟨hb, hc, h1, ho0⟩)
      · exfalso
        apply hno4
        simp only [pow_succ', pow_zero, mul_one, Perm.mul_apply, hc, hb, ho1, h1]

/-! ### 4. Variable-Diamond Orientation Forcing -/

private theorem varDiamond_zero_spec {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    (r : Fin m) (h0 : segCount G r = 0) :
    (extractAssign G σ r = true ∧
      σ (.varTop r) = .varSpine r 0 ∧
      σ (.varSpine r 0) = .varSpine r (spineLast r) ∧
      σ (.varSpine r (spineLast r)) = varBot G.pos r) ∨
    (extractAssign G σ r = false ∧
      σ (.varTop r) = .varSpine r (spineLast r) ∧
      σ (.varSpine r (spineLast r)) = .varSpine r 0 ∧
      σ (.varSpine r 0) = varBot G.pos r) := by
  have hne := zero_ne_spineLast G r
  -- Both `true` (`0 → last`) and `false` (`last → 0`) branches force `a → b → varBot`.
  have hdir : ∀ {a b : Fin (max 1 (segCount G r) + 1)},
      (a = 0 ∧ b = spineLast r) ∨ (a = spineLast r ∧ b = 0) →
      σ (.varTop r) = .varSpine r a →
      σ (.varSpine r a) = .varSpine r b ∧ σ (.varSpine r b) = varBot G.pos r := by
    intro a b hpair hta
    have hab : a ≠ b :=
      hpair.elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hne) (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hne.symm)
    have hpre := hcAllow_in_varSpine G (σ.apply_symm_apply (.varSpine r b) ▸ hv.allow _)
    have hstep : σ (.varSpine r a) = .varSpine r b := by
      rcases hpre with ⟨ht, _⟩ | ⟨_, ⟨hb1, hs0⟩ | ⟨hb0, hs1⟩⟩ | ⟨hpos, _⟩
      · exfalso
        have htop : σ (.varTop r) = .varSpine r b := by
          rw [← ht, σ.apply_symm_apply]
        rw [hta] at htop
        exact hab (eq_of_heq (HCVertex.varSpine.inj htop).2)
      · rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · rw [← hs0, σ.apply_symm_apply]
        · exact absurd hb1 hne
      · rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact absurd hb0.symm hne
        · rw [← hs1, σ.apply_symm_apply]
      · omega
    refine ⟨hstep, ?_⟩
    by_contra hb
    have hout := hv.allow (.varSpine r b)
    dsimp only [hcAllow, hcEdgeLabel] at hout
    rw [ite_eq_right (fun h => hb h.1), ite_eq_left h0] at hout
    split_ifs at hout with hbridge
    · rcases hbridge with ⟨hb0, hto1⟩ | ⟨hb1, hto0⟩
      · rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hne (Fin.ext hb0.symm)
        · exact absurd (σ.injective (hta.trans hto1.symm)) (fun h => by cases h)
      · rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact absurd (σ.injective (hta.trans hto0.symm)) (fun h => by cases h)
        · exact hne hb1
    · cases hout
  rcases hcAllow_varTop G (hv.allow (.varTop r)) with ht0 | ht1
  · obtain ⟨h01, h1bot⟩ := hdir (Or.inl ⟨rfl, rfl⟩) ht0
    exact Or.inl ⟨decide_eq_true ht0, ht0, h01, h1bot⟩
  · obtain ⟨h10, h0bot⟩ := hdir (Or.inr ⟨rfl, rfl⟩) ht1
    have hfalse : extractAssign G σ r = false := by
      dsimp only [extractAssign]
      rw [decide_eq_false_iff_not, ht1]
      intro h
      exact hne (eq_of_heq (HCVertex.varSpine.inj h).2).symm
    exact Or.inr ⟨hfalse, ht1, h10, h0bot⟩

private theorem varSw_rev_of_to_spine {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) {r : Fin m} {l : Fin (segCount G r)}
    {u : Fin (max 1 (segCount G r) + 1)} (h : σ (.varSw r l 0) = .varSpine r u) :
    σ (.varSw r l 1) = .varSw r l 0 := by
  rcases varSw_cases G hv r l with hfwd | hlr | hrl
  · rw [hfwd.zero_eq] at h
    cases h
  · exact hlr.mid_eq
  · exact hrl.mid_eq

private theorem preimage_varSw_of_rev {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) {r : Fin m} {l : Fin (segCount G r)} {p : Fin 3}
    {x : HCVertex k m (segCount G)} (hrev : σ (.varSw r l 1) = .varSw r l 0)
    (hσx : σ x = .varSw r l p) :
    (∃ q : Fin 3, x = .varSw r l q) ∨
    x = .varSpine r (spineLeft l) ∨
    x = .varSpine r (spineRight l) := by
  fin_cases p
  · exact Or.inl ⟨1, σ.injective (hσx.trans hrev.symm)⟩
  · rcases varSw_cases G hv r l with hfwd | hlr | hrl
    · cases hrev.symm.trans hfwd.mid_eq
    · exact Or.inl ⟨2, σ.injective (hσx.trans hlr.two_eq.symm)⟩
    · exact Or.inl ⟨2, σ.injective (hσx.trans hrl.two_eq.symm)⟩
  · rcases varSw_cases G hv r l with hfwd | hlr | hrl
    · cases hrev.symm.trans hfwd.mid_eq
    · exact Or.inr (Or.inl (σ.injective (hσx.trans hlr.spine_enter.symm)))
    · exact Or.inr (Or.inr (σ.injective (hσx.trans hrl.spine_enter.symm)))

private theorem hcAllow_varSpine_out_of_pos {r : Fin m}
    {j : Fin (max 1 (segCount G r) + 1)} {y : HCVertex k m (segCount G)}
    (hpos : 0 < segCount G r) (h : hcAllow G (.varSpine r j) y) :
    y = varBot G.pos r ∨
    (∃ j' : Fin (max 1 (segCount G r) + 1), y = .varSpine r j' ∧ j.val + 1 = j'.val) ∨
    (∃ l : Fin (segCount G r), y = .varSw r l 2 ∧ (l.val = j.val ∨ l.val + 1 = j.val)) := by
  dsimp only [hcAllow, hcEdgeLabel] at h
  by_cases hb : y = varBot G.pos r
  · exact Or.inl hb
  · rw [ite_eq_right (fun h' => hb h'.1), ite_eq_right (Nat.ne_of_gt hpos)] at h
    cases y with
    | varSpine r' j' =>
      rcases isSome_ite_none.1 h with ⟨rfl, hj'⟩
      exact Or.inr (Or.inl ⟨j', rfl, hj'⟩)
    | varSw r' l p =>
      rcases isSome_ite_none.1 h with ⟨rfl, rfl, hl⟩
      exact Or.inr (Or.inr ⟨l, rfl, hl⟩)
    | _ => cases h

omit [Zero K] [One K] in
/-- Forced left-to-right traversal structure of variable diamond `r` when
`extractAssign G σ r = true`. -/
private structure VarDiamondTrue (σ : Perm (HCVertex k m (segCount G))) (r : Fin m) : Prop where
  top_eq : σ (.varTop r) = .varSpine r 0
  exit_eq : σ (.varSpine r (spineLast r)) = varBot G.pos r
  seg : ∀ l : Fin (segCount G r),
    (σ (.varSw r l 1) = .varSw r l 2 ∧
      σ (.varSpine r (spineLeft l)) = .varSpine r (spineRight l)) ∨
    VarSwRevLR G σ r l

omit [Zero K] [One K] in
/-- Forced right-to-left traversal structure of variable diamond `r` when
`extractAssign G σ r = false`. -/
private structure VarDiamondFalse (σ : Perm (HCVertex k m (segCount G))) (r : Fin m) : Prop where
  top_eq : σ (.varTop r) = .varSpine r (spineLast r)
  exit_eq : σ (.varSpine r 0) = varBot G.pos r
  seg : ∀ l : Fin (segCount G r), VarSwRevRL G σ r l

/-- For `segCount G r > 0` and `α r = true`, every spine step `l → l + 1` is forced left-to-right
(direct bypass if `varSw r l` is Forward; reverse L→R detour if `varSw r l` is Reverse) and the
rightmost spine vertex exits to `varBot`. -/
private theorem varDiamond_pos_true {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    (r : Fin m) (hpos : 0 < segCount G r) (htrue : extractAssign G σ r = true) :
    VarDiamondTrue G σ r := by
  have ht0 : σ (.varTop r) = .varSpine r 0 := of_decide_eq_true htrue
  have hcard11 := eleven_le_card_hcVertex G
  have hne0last := zero_ne_spineLast G r
  -- Cut argument at every segment boundary `l | l + 1`: `σ` must cross from left to right.
  have hseg : ∀ l : Fin (segCount G r),
      (σ (.varSw r l 1) = .varSw r l 2 ∧
        σ (.varSpine r (spineLeft l)) = .varSpine r (spineRight l)) ∨
      VarSwRevLR G σ r l := by
    intro l
    let T : Set (HCVertex k m (segCount G)) :=
      { x | (∃ u : Fin (max 1 (segCount G r) + 1), l.val + 1 ≤ u.val ∧ x = .varSpine r u) ∨
            (∃ (l' : Fin (segCount G r)) (p : Fin 3),
              l.val + 1 ≤ l'.val ∧ x = .varSw r l' p ∧ σ (.varSw r l' 1) = .varSw r l' 0) }
    have ha : HCVertex.varSpine r (spineLast r) ∈ T :=
      Or.inl ⟨spineLast r, by
        simp only [Fin.val_last]
        omega, rfl⟩
    have hb : HCVertex.varTop r ∉ T :=
      fun | Or.inl ⟨_, _, h⟩ | Or.inr ⟨_, _, _, h, _⟩ => by cases h
    obtain ⟨x, hxnot, hxin⟩ := exists_enter_of_isCycleOn hv.isCycle ha hb
    -- Any edge entering the right half `T` from outside must cross at segment `l`.
    have hboundary :
        (x = .varSpine r (spineLeft l) ∧ σ x = .varSpine r (spineRight l)) ∨
        (x = .varSw r l 0 ∧ σ x = .varSpine r (spineRight l)) := by
      rcases hxin with ⟨u, hu_ge, hσx⟩ | ⟨l', p, hl'_ge, hσx, hrev⟩
      · rcases hcAllow_in_varSpine G (hσx ▸ hv.allow x) with
          ⟨rfl, hu0 | hulast⟩ | ⟨hz, _⟩ | ⟨_, ⟨j', rfl, hj'⟩ | ⟨l', rfl, hl' | hl'⟩⟩
        · rw [hu0] at hu_ge
          simp only [Fin.val_zero] at hu_ge
          omega
        · rw [ht0] at hσx
          exact absurd ((eq_of_heq (HCVertex.varSpine.inj hσx).2).trans hulast) hne0last
        · omega
        · by_cases hj_eq : j'.val = l.val
          · have hu_eq : u = spineRight l := Fin.ext (hj'.symm.trans (congrArg Nat.succ hj_eq))
            exact Or.inl ⟨congrArg (HCVertex.varSpine r) (Fin.ext hj_eq),
              hσx.trans (congrArg (HCVertex.varSpine r) hu_eq)⟩
          · exact absurd (Or.inl ⟨j', by omega, rfl⟩) hxnot
        · exact absurd (Or.inr ⟨l', 0, by omega, rfl, varSw_rev_of_to_spine G hv hσx⟩) hxnot
        · by_cases hl'_eq : l'.val = l.val
          · cases Fin.ext hl'_eq
            have hu_eq : u = spineRight l := Fin.ext hl'.symm
            exact Or.inr ⟨rfl, hσx.trans (congrArg (HCVertex.varSpine r) hu_eq)⟩
          · exact absurd (Or.inr ⟨l', 0, by omega, rfl, varSw_rev_of_to_spine G hv hσx⟩) hxnot
      · exfalso
        rcases preimage_varSw_of_rev G hv hrev hσx with ⟨q, rfl⟩ | rfl | rfl
        · exact hxnot (Or.inr ⟨l', q, hl'_ge, rfl, hrev⟩)
        · exact hxnot (Or.inl ⟨_, hl'_ge, rfl⟩)
        · exact hxnot (Or.inl ⟨_, Nat.le_succ_of_le hl'_ge, rfl⟩)
    -- Match the boundary edge against the 3-way switch dichotomy at `varSw r l`.
    rcases hboundary with ⟨rfl, hdirect⟩ | ⟨rfl, hsw_exit⟩
    · rcases varSw_cases G hv r l with hfwd | hlr | hrl
      · exact Or.inl ⟨hfwd.mid_eq, hdirect⟩
      · have hs0 := hlr.spine_enter
        rw [hdirect] at hs0
        cases hs0
      · exfalso
        refine pow_ne_self_of_isCycleOn hv.isCycle (d := 5) (by omega) (by omega)
          (.varSpine r (spineLeft l)) ?_
        simp only [pow_succ', pow_zero, mul_one, Perm.mul_apply, hdirect, hrl.spine_enter,
          hrl.two_eq, hrl.mid_eq, hrl.zero_exit]
    · rcases varSw_cases G hv r l with hfwd | hlr | hrl
      · have ha' := hfwd.zero_eq
        rw [ha'] at hsw_exit
        cases hsw_exit
      · exact Or.inr hlr
      · exfalso
        have hval := congrArg Fin.val
          (eq_of_heq (HCVertex.varSpine.inj (hrl.zero_exit.symm.trans hsw_exit)).2)
        dsimp only at hval
        omega
  -- Conclude that the rightmost spine vertex must exit to `varBot`.
  refine ⟨ht0, ?_, hseg⟩
  rcases hcAllow_varSpine_out_of_pos G hpos (hv.allow (.varSpine r (spineLast r))) with
    hb | ⟨j', _, hj'⟩ | ⟨l', hval, h1 | h2⟩
  · exact hb
  · simp only [Fin.val_last] at hj'
    omega
  · simp only [Fin.val_last] at h1
    omega
  · rcases hseg l' with ⟨hfwd, _⟩ | hlr
    · cases σ.injective (hval.trans hfwd.symm)
    · have hv' := congrArg Fin.val (eq_of_heq (HCVertex.varSpine.inj
        (σ.injective (hval.trans hlr.spine_enter.symm))).2)
      simp only [Fin.val_last] at hv' h2
      omega

/-- For `segCount G r > 0` and `α r = false`, every gated switch `varSw r l` is forced into
Reverse R→L (disabling all `r`-gated DAG edges) and `varSpine r 0` exits to `varBot`. -/
private theorem varDiamond_pos_false {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    (r : Fin m) (hpos : 0 < segCount G r) (hfalse : extractAssign G σ r = false) :
    VarDiamondFalse G σ r := by
  have hnot0 : σ (.varTop r) ≠ .varSpine r 0 := of_decide_eq_false hfalse
  have htlast : σ (.varTop r) = .varSpine r (spineLast r) :=
    (hcAllow_varTop G (hv.allow (.varTop r))).resolve_left hnot0
  have hcard11 := eleven_le_card_hcVertex G
  -- Cut argument at every segment boundary `l | l + 1`: `σ` enters the left half via `varSw r l 0`.
  have hseg (l : Fin (segCount G r)) : VarSwRevRL G σ r l := by
    let H : Set (HCVertex k m (segCount G)) :=
      { x | (∃ u : Fin (max 1 (segCount G r) + 1), u.val ≤ l.val ∧ x = .varSpine r u) ∨
            (∃ (l' : Fin (segCount G r)) (p : Fin 3),
              l'.val < l.val ∧ x = .varSw r l' p ∧ σ (.varSw r l' 1) = .varSw r l' 0) }
    have ha : HCVertex.varSpine r 0 ∈ H := Or.inl ⟨0, Nat.zero_le _, rfl⟩
    have hb : HCVertex.varTop r ∉ H :=
      fun | Or.inl ⟨_, _, h⟩ | Or.inr ⟨_, _, _, h, _⟩ => by cases h
    obtain ⟨x, hxnot, hxin⟩ := exists_enter_of_isCycleOn hv.isCycle ha hb
    have hsw_enter : x = .varSw r l 0 ∧ σ x = .varSpine r (spineLeft l) := by
      rcases hxin with ⟨u, hu_le, hσx⟩ | ⟨l', p, hl'_lt, hσx, hrev⟩
      · rcases hcAllow_in_varSpine G (hσx ▸ hv.allow x) with
          ⟨rfl, hu0 | hulast⟩ | ⟨hz, _⟩ | ⟨_, ⟨j', rfl, hj'⟩ | ⟨l', rfl, hl' | hl'⟩⟩
        · exact absurd (hσx.trans (congrArg (HCVertex.varSpine r) hu0)) hnot0
        · rw [hulast] at hu_le
          simp only [Fin.val_last] at hu_le
          omega
        · omega
        · exact absurd (Or.inl ⟨j', by omega, rfl⟩) hxnot
        · by_cases hl'_eq : l'.val = l.val
          · have hle : l' = l := Fin.ext hl'_eq
            subst hle
            exact ⟨rfl, hσx.trans (congrArg (HCVertex.varSpine r) (Fin.ext hl'.symm))⟩
          · exact absurd (Or.inr ⟨l', 0, by omega, rfl, varSw_rev_of_to_spine G hv hσx⟩) hxnot
        · exact absurd (Or.inr ⟨l', 0, by omega, rfl, varSw_rev_of_to_spine G hv hσx⟩) hxnot
      · exfalso
        rcases preimage_varSw_of_rev G hv hrev hσx with ⟨q, rfl⟩ | rfl | rfl
        · exact hxnot (Or.inr ⟨l', q, hl'_lt, rfl, hrev⟩)
        · exact hxnot (Or.inl ⟨spineLeft l', Nat.le_of_lt hl'_lt, rfl⟩)
        · exact hxnot (Or.inl ⟨spineRight l', Nat.succ_le_of_lt hl'_lt, rfl⟩)
    rcases hsw_enter with ⟨rfl, h0s0⟩
    rcases varSw_cases G hv r l with hfwd | hlr | hrl
    · have ha' := hfwd.zero_eq
      rw [ha'] at h0s0
      cases h0s0
    · exfalso
      have hval := congrArg Fin.val
        (eq_of_heq (HCVertex.varSpine.inj (hlr.zero_exit.symm.trans h0s0)).2)
      dsimp only at hval
      omega
    · exact hrl
  -- Conclude that the leftmost spine vertex `varSpine r 0` exits to `varBot`.
  refine ⟨htlast, ?_, hseg⟩
  rcases hcAllow_varSpine_out_of_pos G hpos (hv.allow (.varSpine r 0)) with
    hb | ⟨j', hval, hj'⟩ | ⟨l', hval, h1 | h2⟩
  · exact hb
  · exfalso
    have hrl := hseg ⟨0, hpos⟩
    have h1eq : (⟨1, by omega⟩ : Fin (max 1 (segCount G r) + 1)) = j' :=
      Fin.ext (by
        simp only [Fin.val_zero, zero_add] at hj'
        exact hj')
    refine pow_ne_self_of_isCycleOn hv.isCycle (d := 5) (by omega) (by omega) (.varSpine r 0) ?_
    have hval' : σ (.varSpine r 0) = .varSpine r (spineRight (⟨0, hpos⟩ : Fin (segCount G r))) :=
      hval.trans (by rw [← h1eq])
    simp only [pow_succ', pow_zero, mul_one, Perm.mul_apply, hval', hrl.spine_enter,
      hrl.two_eq, hrl.mid_eq]
    exact hrl.zero_exit
  · exfalso
    have hv' := congrArg Fin.val (eq_of_heq (HCVertex.varSpine.inj
      (σ.injective (hval.trans (hseg l').spine_enter.symm))).2)
    simp only [Fin.val_zero] at hv'
    omega
  · simp only [Fin.val_zero] at h2
    omega

/-! ### 5. DAG Path Extraction and Cycle Uniqueness -/

omit [Zero K] [One K] in
private abbrev DagStepAt (σ : Perm (HCVertex k m (segCount G)))
    (u v : Fin (k + 2)) : Prop :=
  ((∃ wt, G.edge u v = some (wt, none)) ∧ σ (dagSrcV u) = dagDstV v) ∨
  (∃ (r : Fin m) (l : Fin (segCount G r)),
    gatedEdge G r l = (u, v) ∧ extractAssign G σ r = true ∧ VarSwForward G σ r l)

omit [Zero K] [One K] in
private abbrev DagStepExists (σ : Perm (HCVertex k m (segCount G)))
    (u : Fin (k + 2)) : Prop :=
  ∃ v : Fin (k + 2),
    G.IsActiveEdge (extractAssign G σ) u v ∧ u.val < v.val ∧
    (v = G.snk ∨ ∃ j ∈ extractActive G σ, v = G.internal j) ∧
    DagStepAt G σ u v

/-- Unified outgoing-edge classification from `dagSrcV u` for `u = src` or `u = internal i`
(excluding the inactive coupler return edge `.dagOut i → .eqSw2 i 0`). -/
private theorem hcAllow_dagSrcV {u : Fin (k + 2)} {y : HCVertex k m (segCount G)}
    (hu : u = G.src ∨ ∃ i : Fin k, u = G.internal i)
    (hne : ∀ i : Fin k, u = G.internal i → y ≠ .eqSw2 i 0)
    (h : hcAllow G (dagSrcV u) y) :
    (∃ v : Fin (k + 2), ∃ wt, (v = G.snk ∨ ∃ j : Fin k, v = G.internal j) ∧
      G.edge u v = some (wt, none) ∧ y = dagDstV v) ∨
    (∃ (r : Fin m) (l : Fin (segCount G r)), (gatedEdge G r l).1 = u ∧ y = .varSw r l 0) := by
  have hunpack : ∀ (v : Fin (k + 2)),
      (match G.edge u v with | some (wt, none) => some wt | _ => none).isSome = true →
      ∃ wt, G.edge u v = some (wt, none) := fun v hm => by
    cases he : G.edge u v with
    | none =>
      rw [he] at hm
      cases hm
    | some q =>
      rcases q with ⟨wt, _ | r⟩
      · exact ⟨wt, rfl⟩
      · rw [he] at hm
        cases hm
  rcases hu with rfl | ⟨i, rfl⟩
  · rw [dagSrcV_src] at h
    dsimp only [hcAllow, hcEdgeLabel] at h
    cases y with
    | dagIn j =>
      obtain ⟨wt, he⟩ := hunpack (G.internal j) h
      exact Or.inl ⟨G.internal j, wt, Or.inr ⟨j, rfl⟩, he, (dagDstV_internal G j).symm⟩
    | varSw r l p =>
      rcases isSome_ite_none.1 h with ⟨rfl, h1⟩
      exact Or.inr ⟨r, l, h1, rfl⟩
    | _ => cases h
  · rw [dagSrcV_internal] at h
    dsimp only [hcAllow, hcEdgeLabel] at h
    cases y with
    | eqSw2 i' p =>
      rcases isSome_ite_none.1 h with ⟨rfl, rfl⟩
      exact absurd rfl (hne i' rfl)
    | dagIn j =>
      obtain ⟨wt, he⟩ := hunpack (G.internal j) h
      exact Or.inl ⟨G.internal j, wt, Or.inr ⟨j, rfl⟩, he, (dagDstV_internal G j).symm⟩
    | snk =>
      obtain ⟨wt, he⟩ := hunpack G.snk h
      exact Or.inl ⟨G.snk, wt, Or.inl rfl, he, (dagDstV_snk G).symm⟩
    | varSw r l p =>
      rcases isSome_ite_none.1 h with ⟨rfl, h1⟩
      exact Or.inr ⟨r, l, h1, rfl⟩
    | _ => cases h

/-- Every active DAG source vertex (`src` or `internal i` with `i ∈ extractActive G σ`) takes a
unique active DAG edge (direct ungated or Forward-mode gated) to an active target (`internal j`
with `j ∈ extractActive G σ` or `snk`). -/
private theorem dagStep_of_validCycle {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    {u : Fin (k + 2)} (hu : u = G.src ∨ ∃ i ∈ extractActive G σ, u = G.internal i) :
    DagStepExists G σ u := by
  have hdagIn_active : ∀ j : Fin k, ∀ x : HCVertex k m (segCount G),
      σ x = .dagIn j → x ≠ .eqSw1 j 2 → j ∈ extractActive G σ := fun j x hx hne => by
    simp only [extractActive, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases eqCoupler_cases G hv j with hA | hB
    · exact hA.eqSw1_mid
    · exact absurd (σ.injective (hx.trans hB.eqSw1_two.symm)) hne
  have hne_sw2 : ∀ i : Fin k, u = G.internal i → σ (dagSrcV u) ≠ .eqSw2 i 0 := fun i hui => by
    rcases hu with rfl | ⟨i', hi', hEq⟩
    · exact absurd (congrArg Fin.val hui) (Nat.succ_ne_zero _).symm
    · have hii' : i = i' := Fin.ext (by
        have hval := congrArg Fin.val (hui.symm.trans hEq)
        dsimp only [internal] at hval
        omega)
      subst hii'
      rw [hui, dagSrcV_internal]
      exact (eqCoupler_of_mem_extractActive G hv hi').dagOut_ne_eqSw2
  rcases hcAllow_dagSrcV G (hu.imp id fun ⟨i, _, h⟩ => ⟨i, h⟩) hne_sw2 (hv.allow (dagSrcV u)) with
    ⟨v, wt, hv_kind, hedge, hσu⟩ | ⟨r, l, h1, hσu⟩
  · -- Direct ungated DAG edge `u → v`.
    have hv_mem : v = G.snk ∨ ∃ j ∈ extractActive G σ, v = G.internal j :=
      hv_kind.imp id fun ⟨j, hvj⟩ =>
        ⟨j, hdagIn_active j (dagSrcV u) (hσu.trans (hvj ▸ dagDstV_internal G j)) (fun h => by
          rcases hu with rfl | ⟨i, _, rfl⟩
          · exact nomatch (dagSrcV_src G).symm.trans h
          · exact nomatch (dagSrcV_internal G i).symm.trans h), hvj⟩
    exact ⟨v, ⟨wt, none, hedge, fun _ hr => by cases hr⟩, G.acyclic _ _ (hedge ▸ rfl), hv_mem,
      Or.inl ⟨⟨wt, hedge⟩, hσu⟩⟩
  · -- Gated DAG edge via Forward-mode `varSw r l`.
    have hfwd : VarSwForward G σ r l := (varSw_cases G hv r l).resolve_right (by
      rintro (hlr | hrl)
      · exact absurd (σ.injective (hσu.trans hlr.mid_eq.symm)) (dagSrcV_ne_varSw G u r l 1)
      · exact absurd (σ.injective (hσu.trans hrl.mid_eq.symm)) (dagSrcV_ne_varSw G u r l 1))
    have hα : extractAssign G σ r = true := by
      cases hval : extractAssign G σ r with
      | true => rfl
      | false =>
        have hrev := ((varDiamond_pos_false G hv r (Nat.zero_lt_of_lt l.isLt) hval).seg l).mid_eq
        rw [hfwd.mid_eq] at hrev
        cases hrev
    set v := (gatedEdge G r l).2
    have huv : gatedEdge G r l = (u, v) := Prod.ext h1 rfl
    obtain ⟨wt, hedge⟩ := gatedEdge_spec G r l
    rw [huv] at hedge
    have hlt : u.val < v.val := G.acyclic u v (hedge ▸ rfl)
    have hv_mem : v = G.snk ∨ ∃ j ∈ extractActive G σ, v = G.internal j := by
      by_cases hvT : v.val = k + 1
      · exact Or.inl (Fin.ext hvT)
      · let j : Fin k := ⟨v.val - 1, by omega⟩
        have hvj : v = G.internal j := Fin.ext (Nat.sub_add_cancel (by omega)).symm
        exact Or.inr ⟨j, hdagIn_active j (.varSw r l 2)
          (hfwd.two_eq.trans ((congrArg dagDstV hvj).trans (dagDstV_internal G j)))
          (fun h => by cases h), hvj⟩
    exact ⟨v, ⟨wt, some r, hedge, fun _ hr' => Option.some.inj hr' ▸ hα⟩, hlt, hv_mem,
      Or.inr ⟨r, l, huv, hα, hfwd⟩⟩

/-- Core combinatorial theorem on a valid cycle `σ`: `(extractAssign G σ, extractActive G σ)` is
an active `src → snk` path of `G`, and `σ` traverses every consecutive edge of
`G.chainNodes (extractActive G σ)` directly (if ungated) or via its Forward-mode `varSw` (if
gated). -/
private theorem validCycle_dag_spec {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ) :
    G.IsActivePath (extractAssign G σ) (extractActive G σ) ∧
    (∀ (t : ℕ) (ht : t + 1 < (G.chainNodes (extractActive G σ)).length),
      DagStepAt G σ ((G.chainNodes (extractActive G σ))[t]'(by omega))
        ((G.chainNodes (extractActive G σ))[t + 1])) := by
  set S := extractActive G σ
  set L := G.chainNodes S
  have hlen2 : 2 ≤ L.length := chainNodes_length_ge_two G S
  have hpw : L.Pairwise (· < ·) := pairwise_lt_chainNodes G S
  have hnd : L.Nodup := hpw.imp ne_of_lt
  have hlt_idx : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a < b → L[a] < L[b] := fun ha hb hab => List.pairwise_iff_getElem.1 hpw _ _ ha hb hab
  -- Every non-final entry of `L` is an active DAG source vertex, so it takes an active step `f t`.
  have hsrc_mem : ∀ (t : Fin (L.length - 1)),
      L[t.val]'(by omega) = G.src ∨ ∃ i ∈ S, L[t.val]'(by omega) = G.internal i := fun t => by
    have ht_lt : t.val < L.length := by omega
    rcases (mem_chainNodes_iff G S L[t.val]).1 (List.getElem_mem ht_lt) with h0 | hi | hsnk
    · exact Or.inl h0
    · exact Or.inr hi
    · have hlt := hlt_idx (a := t.val) (b := L.length - 1) (by omega) (by omega) (by omega)
      rw [hsnk, chainNodes_getElem_last G S] at hlt
      exact absurd hlt (lt_irrefl _)
  choose f hf_act hf_lt hf_mem hf_step using fun t : Fin (L.length - 1) =>
    dagStep_of_validCycle G hv (hsrc_mem t)
  -- Map each successor `f t` to its index `g t + 1` in the tail of `L`.
  have hf_in_tail : ∀ t : Fin (L.length - 1),
      ∃ j : Fin (L.length - 1), L[j.val + 1]'(by omega) = f t := fun t => by
    have hmem : f t ∈ L := (mem_chainNodes_iff G S _).2
      ((hf_mem t).elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl))
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmem
    have hpos : 0 < idx := Nat.pos_of_ne_zero fun hi0 => by
      subst hi0
      have h := hf_lt t
      rw [← hget, chainNodes_getElem_zero G S] at h
      exact Nat.not_lt_zero _ h
    exact ⟨⟨idx - 1, by omega⟩, by simpa only [Nat.sub_add_cancel hpos] using hget⟩
  choose g hg using hf_in_tail
  -- Since `g` is injective and inflationary (`t ≤ g t`) on a finite type, `g = id`.
  have hg_inj : Function.Injective g := fun t₁ t₂ hgeq => by
    have hfeq : f t₁ = f t₂ := (hg t₁).symm.trans (by rw [hgeq, hg t₂])
    have hle1 : (L[t₁.val]'(by omega)).val ≤ k :=
      Nat.le_of_lt_succ ((hf_lt t₁).trans_le (Nat.le_of_lt_succ (f t₁).isLt))
    have hle2 : (L[t₂.val]'(by omega)).val ≤ k :=
      Nat.le_of_lt_succ ((hf_lt t₂).trans_le (Nat.le_of_lt_succ (f t₂).isLt))
    have hu_eq : L[t₁.val]'(by omega) = L[t₂.val]'(by omega) := by
      rcases hf_step t₁ with ⟨_, h1⟩ | ⟨r₁, l₁, he1, _, hfwd1⟩
      · rcases hf_step t₂ with ⟨_, h2⟩ | ⟨r₂, l₂, he2, _, hfwd2⟩
        · exact dagSrcV_inj_of_le G hle1 hle2 (σ.injective (h1.trans (hfeq ▸ h2.symm)))
        · have h2 : σ (.varSw r₂ l₂ 2) = dagDstV (f t₂) := by
            simpa only [he2] using hfwd2.two_eq
          exact absurd (σ.injective (h1.trans (hfeq ▸ h2.symm))) (dagSrcV_ne_varSw G _ _ _ _)
      · have h1 : σ (.varSw r₁ l₁ 2) = dagDstV (f t₁) := by
          simpa only [he1] using hfwd1.two_eq
        rcases hf_step t₂ with ⟨_, h2⟩ | ⟨r₂, l₂, he2, _, hfwd2⟩
        · exact absurd (σ.injective (h2.trans (hfeq.symm ▸ h1.symm))) (dagSrcV_ne_varSw G _ _ _ _)
        · have h2 : σ (.varSw r₂ l₂ 2) = dagDstV (f t₂) := by
            simpa only [he2] using hfwd2.two_eq
          have hsw := σ.injective (h1.trans (hfeq ▸ h2.symm))
          obtain ⟨rfl, hl, _⟩ := HCVertex.varSw.inj hsw
          obtain rfl : l₁ = l₂ := eq_of_heq hl
          exact (Prod.mk.inj (he1.symm.trans he2)).1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hu_eq)
  have hg_le : ∀ t : Fin (L.length - 1), t.val ≤ (g t).val := fun t => by
    by_contra hlt'
    have hle_t : (g t).val + 1 ≤ t.val := by omega
    have hmono : L[(g t).val + 1]'(by omega) ≤ L[t.val]'(by omega) :=
      (eq_or_lt_of_le hle_t).elim
        (fun heq => le_of_eq (by congr 1))
        (fun hlt => le_of_lt (hlt_idx (by omega) (by omega) hlt))
    rw [hg t] at hmono
    have hlt := hf_lt t
    change (f t).val ≤ _ at hmono
    omega
  have hg_id : ∀ t : Fin (L.length - 1), g t = t := by
    let e := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg_inj)
    have hpt := (Finset.sum_eq_sum_iff_of_le (fun t _ => hg_le t)).1
      (Equiv.sum_comp e Fin.val).symm
    exact fun t => Fin.ext (hpt t (Finset.mem_univ t)).symm
  have hf_succ (t : ℕ) (ht : t + 1 < L.length) : f ⟨t, by omega⟩ = L[t + 1] :=
    (hg ⟨t, by omega⟩).symm.trans (by rw [hg_id ⟨t, by omega⟩])
  refine ⟨List.isChain_iff_getElem.2 fun t ht => ?_, fun t ht => ?_⟩
  · have htL : t + 1 < L.length := ht
    change G.IsActiveEdge (extractAssign G σ) L[t] L[t + 1]
    rw [← hf_succ t htL]
    exact hf_act ⟨t, by omega⟩
  · have htL : t + 1 < L.length := ht
    simpa only [hf_succ t htL] using hf_step ⟨t, by omega⟩

omit [Zero K] [One K] in
/-- Any non-sink entry of `G.chainNodes S` has index strictly before the final position. -/
private theorem chainNodes_idx_lt_pred (S : Finset (Fin k)) {t : ℕ}
    (ht : t < (G.chainNodes S).length) {u : Fin (k + 2)} (hget : (G.chainNodes S)[t] = u)
    (hu : u.val ≤ k) : t + 1 < (G.chainNodes S).length := by
  by_contra hge
  have htlast : t = (G.chainNodes S).length - 1 := by omega
  subst htlast
  rw [chainNodes_getElem_last G S] at hget
  have : u.val = k + 1 := congrArg Fin.val hget.symm
  omega

/-- A gated switch `varSw r l` is in Forward mode iff its edge is traversed by `chainNodes S`. -/
private theorem validCycle_varSw_fwd_iff {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) (r : Fin m) (l : Fin (segCount G r)) :
    σ (.varSw r l 1) = .varSw r l 2 ↔
      gatedEdge G r l ∈
        (G.chainNodes (extractActive G σ)).zip (G.chainNodes (extractActive G σ)).tail := by
  have hspec := (validCycle_dag_spec G hv).2
  constructor
  · intro hfwd
    have hsw : VarSwForward G σ r l := (varSw_cases G hv r l).resolve_right (by
      rintro (hlr | hrl)
      · cases hfwd.symm.trans hlr.mid_eq
      · cases hfwd.symm.trans hrl.mid_eq)
    set u := (gatedEdge G r l).1
    have hu_le : u.val ≤ k :=
      Nat.le_of_lt_succ ((gatedEdge_lt G r l).trans_le (Nat.le_of_lt_succ (gatedEdge G r l).2.isLt))
    have hu_mem : u = G.src ∨ ∃ i ∈ extractActive G σ, u = G.internal i := by
      by_cases hu0 : u.val = 0
      · exact Or.inl (Fin.ext hu0)
      · let i : Fin k := ⟨u.val - 1, by omega⟩
        have hui : u = G.internal i := Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hu0)).symm
        have hiS : i ∈ extractActive G σ := Classical.byContradiction fun hni => by
          have hsrc : σ (dagSrcV u) = .varSw r l 0 := hsw.src_eq
          have hout := (eqCoupler_of_not_mem_extractActive G hv hni).dagOut_eq
          rw [hui, dagSrcV_internal, hout] at hsrc
          cases hsrc
        exact Or.inr ⟨i, hiS, hui⟩
    have hu_in_L : u ∈ G.chainNodes (extractActive G σ) :=
      (mem_chainNodes_iff G _ u).2 (hu_mem.imp id Or.inl)
    obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.1 hu_in_L
    have ht1 : t + 1 < (G.chainNodes (extractActive G σ)).length :=
      chainNodes_idx_lt_pred G _ ht hget hu_le
    change ((gatedEdge G r l).1, (gatedEdge G r l).2) ∈
      (G.chainNodes (extractActive G σ)).consecutivePairs
    rw [List.mem_consecutivePairs_iff_exists_getElem]
    refine ⟨t, ht1, hget, ?_⟩
    rcases hspec t ht1 with ⟨_, hdir⟩ | ⟨r', l', he', _, hfwd'⟩
    · rw [hget] at hdir
      exact absurd (hsw.src_eq.symm.trans hdir).symm (dagDstV_ne_varSw G _ r l 0)
    · have h0' : σ (dagSrcV u) = .varSw r' l' 0 := by
        simpa only [he', hget] using hfwd'.src_eq
      have hsw' := hsw.src_eq.symm.trans h0'
      obtain ⟨rfl, hl, _⟩ := HCVertex.varSw.inj hsw'
      obtain rfl : l = l' := eq_of_heq hl
      exact (Prod.mk.inj he').2.symm
  · intro hmem
    change ((gatedEdge G r l).1, (gatedEdge G r l).2) ∈
      (G.chainNodes (extractActive G σ)).consecutivePairs at hmem
    rw [List.mem_consecutivePairs_iff_exists_getElem] at hmem
    obtain ⟨t, ht1, h1, h2⟩ := hmem
    rcases hspec t ht1 with ⟨⟨wt, hnone⟩, _⟩ | ⟨r', l', he', _, hfwd'⟩
    · obtain ⟨wt', hsome⟩ := gatedEdge_spec G r l
      rw [← h1, ← h2, hnone] at hsome
      cases hsome
    · have heq : gatedEdge G r' l' = gatedEdge G r l := he'.trans (Prod.ext h1 h2)
      obtain rfl : r' = r := gatedEdge_gate_eq G heq
      obtain rfl : l' = l := gatedEdge_inj_same G r' heq
      exact hfwd'.mid_eq

omit [Zero K] [One K] in
/-- Deterministic next vertex on the DAG path `G.chainNodes S` from `u`. -/
private def nextDagV (S : Finset (Fin k)) (u : Fin (k + 2)) : HCVertex k m (segCount G) :=
  let L := G.chainNodes S
  let v := L.getD (L.idxOf u + 1) G.snk
  match G.edge u v with
  | some (_, some r) =>
    match findGatedIdx G r (u, v) with
    | some l => .varSw r l 0
    | none => dagDstV v
  | _ => dagDstV v

omit [Zero K] [One K] in
/-- Deterministic successor map of the unique Hamiltonian cycle corresponding to `(α, S)`. -/
private def nextV (α : Fin m → Bool) (S : Finset (Fin k)) :
    HCVertex k m (segCount G) → HCVertex k m (segCount G)
  | .src => nextDagV G S G.src
  | .snk => afterSnk G.pos
  | .dagIn i => .dagOut i
  | .dagOut i => if i ∈ S then nextDagV G S (G.internal i) else .eqSw2 i 0
  | .master i => if i ∈ S then .eqSw1 i 2 else .eqSw1 i 0
  | .eqSw1 i p =>
    match p with
    | ⟨0, _⟩ => if i ∈ S then .eqSw2 i 2 else .eqSw1 i 1
    | ⟨1, _⟩ => if i ∈ S then .eqSw1 i 0 else .eqSw1 i 2
    | ⟨2, _⟩ => if i ∈ S then .eqSw1 i 1 else .dagIn i
  | .eqSw2 i p =>
    match p with
    | ⟨0, _⟩ => if i ∈ S then nextMaster i else .eqSw2 i 1
    | ⟨1, _⟩ => if i ∈ S then .eqSw2 i 0 else .eqSw2 i 2
    | ⟨2, _⟩ => if i ∈ S then .eqSw2 i 1 else nextMaster i
  | .varTop r => if α r then .varSpine r 0 else .varSpine r (spineLast r)
  | .varSpine r j =>
    if h0 : segCount G r = 0 then
      if α r then if j = 0 then .varSpine r (spineLast r) else varBot G.pos r
      else if j = spineLast r then .varSpine r 0 else varBot G.pos r
    else if α r then
      if h : j.val < segCount G r then
        if isUsedEdge G S (gatedEdge G r ⟨j.val, h⟩) then .varSpine r ⟨j.val + 1, by omega⟩
        else .varSw r ⟨j.val, h⟩ 2
      else varBot G.pos r
    else if h0' : j.val = 0 then varBot G.pos r
    else .varSw r ⟨j.val - 1, by omega⟩ 2
  | .varSw r l p =>
    match p with
    | ⟨0, _⟩ =>
      if isUsedEdge G S (gatedEdge G r l) then .varSw r l 1
      else if α r then .varSpine r (spineRight l)
      else .varSpine r (spineLeft l)
    | ⟨1, _⟩ => if isUsedEdge G S (gatedEdge G r l) then .varSw r l 2 else .varSw r l 0
    | ⟨2, _⟩ =>
      if isUsedEdge G S (gatedEdge G r l) then dagDstV (gatedEdge G r l).2 else .varSw r l 1

private theorem validCycle_apply_dagSrcV {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) {u : Fin (k + 2)}
    (hu : u = G.src ∨ ∃ i ∈ extractActive G σ, u = G.internal i) :
    σ (dagSrcV u) = nextDagV G (extractActive G σ) u := by
  set S := extractActive G σ
  set L := G.chainNodes S
  have hu_in : u ∈ L := (mem_chainNodes_iff G S u).2 (hu.imp id Or.inl)
  have ht : L.idxOf u < L.length := List.idxOf_lt_length_of_mem hu_in
  have hget : L[L.idxOf u] = u := List.getElem_idxOf ht
  have hu_le : u.val ≤ k :=
    hu.elim (fun h => h ▸ Nat.zero_le k) fun ⟨i, _, h⟩ => h ▸ i.isLt
  have ht1 : L.idxOf u + 1 < L.length := chainNodes_idx_lt_pred G S ht hget hu_le
  have hgetD : L.getD (L.idxOf u + 1) G.snk = L[L.idxOf u + 1] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1, Option.getD_some]
  have hs := (validCycle_dag_spec G hv).2 (L.idxOf u) ht1
  dsimp only [nextDagV]
  rw [hgetD]
  rw [hget] at hs
  rcases hs with ⟨⟨wt, he⟩, hdir⟩ | ⟨r, l, he, _, hfwd⟩
  · rw [he]
    exact hdir
  · obtain ⟨wt, hedge⟩ := gatedEdge_spec G r l
    have hf := findGatedIdx_gatedEdge G r l
    rw [he] at hedge hf
    rw [hedge]
    dsimp only
    rw [hf]
    simpa only [he] using hfwd.src_eq

/-- One-sided deterministic characterization of valid Hamiltonian cycles: every valid cycle `σ`
agrees pointwise with `nextV G (extractAssign G σ) (extractActive G σ)`. -/
private theorem validCycle_apply_eq_nextV {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) (x : HCVertex k m (segCount G)) :
    σ x = nextV G (extractAssign G σ) (extractActive G σ) x := by
  have hfwd_eq (r : Fin m) (l : Fin (segCount G r)) :
      σ (.varSw r l 1) = .varSw r l 2 ↔
        isUsedEdge G (extractActive G σ) (gatedEdge G r l) = true := by
    rw [validCycle_varSw_fwd_iff G hv, isUsedEdge, decide_eq_true_eq]
  cases x with
  | src => simpa only [dagSrcV_src, nextV] using validCycle_apply_dagSrcV G hv (Or.inl rfl)
  | snk => exact hcAllow_snk G (hv.allow .snk)
  | dagIn i => exact hcAllow_dagIn G (hv.allow (.dagIn i))
  | dagOut i =>
    -- Active internal vertices follow the DAG path; inactive ones return to `eqSw2 i 0`.
    dsimp only [nextV]
    by_cases hi : i ∈ extractActive G σ
    · rw [ite_eq_left hi]
      simpa only [dagSrcV_internal] using validCycle_apply_dagSrcV G hv (Or.inr ⟨i, hi, rfl⟩)
    · rw [ite_eq_right hi]
      exact (eqCoupler_of_not_mem_extractActive G hv hi).dagOut_eq
  | master i | eqSw1 i p | eqSw2 i p =>
    -- Master chain and equality-coupler vertices are determined by `i ∈ extractActive G σ`.
    dsimp only [nextV]
    by_cases hi : i ∈ extractActive G σ
    · have hA := eqCoupler_of_mem_extractActive G hv hi
      first
      | exact (ite_eq_left hi).symm ▸ hA.master_eq
      | (fin_cases p <;> simp only [ite_eq_left hi] <;>
          first | exact hA.eqSw1_zero | exact hA.eqSw1_mid | exact hA.eqSw1_two
                | exact hA.eqSw2_zero | exact hA.eqSw2_mid | exact hA.eqSw2_two)
    · have hB := eqCoupler_of_not_mem_extractActive G hv hi
      first
      | exact (ite_eq_right hi).symm ▸ hB.master_eq
      | (fin_cases p <;> simp only [ite_eq_right hi] <;>
          first | exact hB.eqSw1_zero | exact hB.eqSw1_mid | exact hB.eqSw1_two
                | exact hB.eqSw2_zero | exact hB.eqSw2_mid | exact hB.eqSw2_two)
  | varTop r =>
    dsimp only [nextV]
    cases hv1 : extractAssign G σ r with
    | true => exact (ite_eq_left rfl).symm ▸ of_decide_eq_true hv1
    | false =>
      exact (ite_eq_right (by decide : false ≠ true)).symm ▸
        (hcAllow_varTop G (hv.allow (.varTop r))).resolve_left (of_decide_eq_false hv1)
  | varSpine r j =>
    -- Variable diamond spine vertices: empty diamond vs positive-count `true`/`false` orientations.
    dsimp only [nextV]
    by_cases h0 : segCount G r = 0
    · rw [dite_eq_left h0]
      have h0ne := zero_ne_spineLast G r
      rcases varDiamond_zero_spec G hv r h0 with ⟨ha, _, h0s, hLs⟩ | ⟨ha, _, hLs, h0s⟩ <;>
        rcases spine_eq_zero_or_last G h0 j with rfl | rfl
      · simpa only [ha, ↓reduceIte] using h0s
      · simpa only [ha, ↓reduceIte, h0ne.symm] using hLs
      · simpa only [ha, Bool.false_eq_true, ↓reduceIte, h0ne] using h0s
      · simpa only [ha, Bool.false_eq_true, ↓reduceIte] using hLs
    · have hpos : 0 < segCount G r := Nat.pos_of_ne_zero h0
      rw [dite_eq_right h0]
      cases hv1 : extractAssign G σ r with
      | true =>
        rw [ite_eq_left rfl]
        have hD := varDiamond_pos_true G hv r hpos hv1
        by_cases hlt : j.val < segCount G r
        · rw [dite_eq_left hlt]
          rcases hD.seg ⟨j.val, hlt⟩ with ⟨hf, hs⟩ | hlr
          · exact (ite_eq_left ((hfwd_eq r ⟨j.val, hlt⟩).1 hf)).symm ▸ hs
          · exact (ite_eq_right (fun hu => by
              cases hlr.mid_eq.symm.trans ((hfwd_eq r ⟨j.val, hlt⟩).2 hu))).symm ▸ hlr.spine_enter
        · have hjL : j = spineLast r := Fin.ext (by
            rw [Fin.val_last]
            omega)
          exact (dite_eq_right hlt).symm ▸ hjL.symm ▸ hD.exit_eq
      | false =>
        rw [ite_eq_right (by decide)]
        have hD := varDiamond_pos_false G hv r hpos hv1
        by_cases hj0 : j.val = 0
        · rw [dite_eq_left hj0]
          obtain rfl : j = 0 := Fin.ext hj0
          exact hD.exit_eq
        · rw [dite_eq_right hj0]
          have hlt' : j.val - 1 < segCount G r := by omega
          have hj_eq : j = spineRight (⟨j.val - 1, hlt'⟩ : Fin (segCount G r)) :=
            Fin.ext (Nat.sub_add_cancel (by omega)).symm
          have hstep := (hD.seg ⟨j.val - 1, hlt'⟩).spine_enter
          rw [← hj_eq] at hstep
          exact hstep
  | varSw r l p =>
    -- Gated-edge switch vertices: Forward mode if used, else Reverse L→R or Reverse R→L.
    dsimp only [nextV]
    have hpos : 0 < segCount G r := Nat.zero_lt_of_lt l.isLt
    by_cases hu : isUsedEdge G (extractActive G σ) (gatedEdge G r l) = true
    · have hfwd := (hfwd_eq r l).2 hu
      have hsw : VarSwForward G σ r l := (varSw_cases G hv r l).resolve_right
        (fun | Or.inl hlr => by cases hfwd.symm.trans hlr.mid_eq
             | Or.inr hrl => by cases hfwd.symm.trans hrl.mid_eq)
      fin_cases p <;> simp only [ite_eq_left hu] <;>
        first | exact hsw.zero_eq | exact hsw.mid_eq | exact hsw.two_eq
    · have hnf : σ (.varSw r l 1) ≠ .varSw r l 2 := fun h => hu ((hfwd_eq r l).1 h)
      cases hv1 : extractAssign G σ r with
      | true =>
        have hlr : VarSwRevLR G σ r l :=
          ((varDiamond_pos_true G hv r hpos hv1).seg l).resolve_left fun h => hnf h.1
        fin_cases p <;> simp only [ite_eq_right hu] <;>
          first | exact hlr.zero_exit | exact hlr.mid_eq | exact hlr.two_eq
      | false =>
        have hrl : VarSwRevRL G σ r l := (varDiamond_pos_false G hv r hpos hv1).seg l
        fin_cases p <;> simp only [ite_eq_right hu, ite_eq_right (by decide : false ≠ true)] <;>
          first | exact hrl.zero_exit | exact hrl.mid_eq | exact hrl.two_eq

/-- Every valid Hamiltonian cycle in the switch-gadget graph extracts an active `src → snk` path
of `G`. -/
theorem validCycle_isActivePath {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ) :
    G.IsActivePath (extractAssign G σ) (extractActive G σ) :=
  (validCycle_dag_spec G hv).1

/-- Any two valid Hamiltonian cycles with the same extracted Boolean assignment and active internal
vertex set are identical. -/
theorem validCycle_eq_of_extract_eq {σ₁ σ₂ : Perm (HCVertex k m (segCount G))}
    (hv₁ : ValidCycle G σ₁) (hv₂ : ValidCycle G σ₂)
    (hα : extractAssign G σ₁ = extractAssign G σ₂)
    (hS : extractActive G σ₁ = extractActive G σ₂) : σ₁ = σ₂ :=
  Equiv.ext fun x => by
    rw [validCycle_apply_eq_nextV G hv₁ x, validCycle_apply_eq_nextV G hv₂ x, hα, hS]

end CycleAnalysis

end Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget
