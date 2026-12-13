/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.SymmetricCircuit.CountingInvariance
import CslibFrontier.Computability.Circuit.Boolean.SymmetricCircuit.SupportTheorem
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Tests for `Circuit.Boolean.SymmetricCircuit`

Consolidates concrete witnesses for:
* `Basic`: 26-gate symmetric equality-leaf circuit on `Fin 5` checking `IsSymmetric`, swap
  automorphisms, stabilizer index, and `IsAltSupport` positive (`{0, 1}`) vs negative (`{0}`);
* `SupportTheorem`: `exists_altSupport_of_index_lt_choose` on `Fin 26` point stabilizer forcing
  exact support `S = {0}`;
* `CountingInvariance`: symmetric threshold circuit `atLeastTwoCircuit` exercising non-constancy,
  `eval_eq_of_bijPebbleWinsForever` on `Fin 5`, and `eval_eq_of_size_lt_choose` on `Fin 26`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.SymmetricCircuit

open FirstOrder Language Cslib.Logic.FO Cslib.Circuits.Boolean.SymmetricCircuit

/-! ### 1. `Basic`: 26-gate symmetric circuit on `Fin 5` with `IsAltSupport` boundaries -/

example :
    ∃ (C : RelCircuit Language.empty 5) (g01 g10 : Fin C.size),
      C.size = 26 ∧
      C.IsSymmetric ∧
      (∃ φ, C.IsAut (Equiv.swap (0 : Fin 5) 1) φ ∧ φ g01 = g10 ∧ g01 ≠ g10) ∧
      (C.autGateStabilizer g01).index ≤ 26 ∧
      C.IsAltSupport g01 {0, 1} ∧
      ¬ C.IsAltSupport g01 {0} := by
  let e : Fin (5 * 5 + 1) ≃ (Fin 5 × Fin 5) ⊕ Fin 1 :=
    (finSumFinEquiv (m := 5 * 5) (n := 1)).symm.trans
      (Equiv.sumCongr (finProdFinEquiv (m := 5) (n := 5)).symm (Equiv.refl (Fin 1)))
  let C : RelCircuit Language.empty 5 :=
    { size := 5 * 5 + 1
      op g := match e g with | .inl (u, v) => .eq u v | .inr _ => .or
      children g := match e g with
        | .inl _ => ∅
        | .inr _ => Finset.univ.filter fun h => (e h).isLeft
      rank g := match e g with | .inl _ => 0 | .inr _ => 1
      rank_lt g h hh := by
        cases hg : e g with
        | inl _ => simp [hg] at hh
        | inr _ =>
          simp only [hg, Finset.mem_filter, Finset.mem_univ, true_and] at hh
          cases hh' : e h with
          | inl _ => simp
          | inr _ => simp [hh'] at hh
      out := e.symm (.inr 0) }
  let lift (π : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin C.size) :=
    e.trans ((Equiv.sumCongr (Equiv.prodCongr π π) (Equiv.refl (Fin 1))).trans e.symm)
  have hAut (π : Equiv.Perm (Fin 5)) : C.IsAut π (lift π) := by
    refine ⟨fun g => ?_, fun g => ?_, by simp [C, lift]⟩
    · dsimp only [C, lift]
      cases hg : e g <;> simp [Equiv.apply_symm_apply, hg, GateOp.map]
    · dsimp only [C, lift]
      cases hg : e g with
      | inl _ => simp [Equiv.apply_symm_apply, hg]
      | inr _ =>
        ext x
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply, hg, Equiv.sumCongr_apply,
          Equiv.refl_apply, Sum.map_inr, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_map, Equiv.coe_toEmbedding]
        refine ⟨fun hx => ⟨(lift π).symm x, ?_, (lift π).apply_symm_apply x⟩, ?_⟩
        · dsimp only [lift]
          cases hxe : e x with
          | inl _ => simp [Equiv.apply_symm_apply, hxe]
          | inr _ => simp [hxe] at hx
        · rintro ⟨y, hy, rfl⟩
          cases hye : e y with
          | inl _ => simp [Equiv.apply_symm_apply]
          | inr _ => simp [hye] at hy
  have hSym : C.IsSymmetric := fun π => ⟨lift π, hAut π⟩
  let g01 : Fin C.size := e.symm (.inl (0, 1))
  let g10 : Fin C.size := e.symm (.inl (1, 0))
  refine ⟨C, g01, g10, rfl, hSym, ?_, C.autGateStabilizer_index_le_size hSym g01, ?_, ?_⟩
  · refine ⟨lift (Equiv.swap 0 1), hAut _, by simp [g01, g10, lift], fun h => ?_⟩
    have := congrArg e h; simp [g01, g10] at this
  · intro π hπ
    rw [mem_altFixingSubgroup_iff] at hπ
    rw [C.mem_autGateStabilizer_iff]
    exact ⟨lift π, hAut π, by simp [g01, lift, hπ.1 0 (by simp), hπ.1 1 (by simp)]⟩
  · intro hS
    have hmem := C.mem_altSupport_of_op_eq hS (by decide) (by simp [C, g01] : C.op g01 = .eq 0 1)
    have : (1 : Fin 5) ∈ ({0} : Finset (Fin 5)) := hmem.2
    simp at this

/-! ### 2. `SupportTheorem`: exact singleton support `S = {0}` on `Fin 26` -/

example :
    let H : Subgroup (Equiv.Perm (Fin 26)) :=
      MulAction.stabilizer (Equiv.Perm (Fin 26)) (0 : Fin 26)
    H.index = 26 ∧ ∃ S : Finset (Fin 26), S = {0} ∧ altFixingSubgroup S ≤ H := by
  intro H
  have hH_idx : H.index = 26 := by
    have hcard : Nat.card (Equiv.Perm (Fin 26) ⧸ H) = 26 := by
      have heq := (MulAction.orbitEquivQuotientStabilizer (Equiv.Perm (Fin 26)) (0 : Fin 26)).symm
      rw [Nat.card_congr heq]
      have horb : MulAction.orbit (Equiv.Perm (Fin 26)) (0 : Fin 26) = Set.univ := by
        ext x; simp only [Set.mem_univ, iff_true]; exact ⟨Equiv.swap 0 x, by simp⟩
      rw [horb, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
    rwa [Subgroup.index_eq_card]
  have hidx : H.index < Nat.choose 26 2 := by rw [hH_idx]; decide
  obtain ⟨S, hScard, hSalt⟩ :=
    exists_altSupport_of_index_lt_choose (n := 26) (r := 2) (by omega) H hidx
  have h0_mem : (0 : Fin 26) ∈ S := by
    by_contra h0
    have hcard_c : (Finset.univ \ insert (0 : Fin 26) S).card ≥ 2 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert (0 : Fin 26) S))
      have h2 := Finset.card_insert_le (0 : Fin 26) S
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      omega
    obtain ⟨u, hu, v, hv, huv⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ insert 0 S).card)
    have hu0 : u ≠ 0 := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ Finset.mem_insert_self 0 S)
    have hv0 : v ≠ 0 := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_insert_self 0 S)
    let τ : Equiv.Perm (Fin 26) := Equiv.swap (0 : Fin 26) u * Equiv.swap u v
    have hτ_mem : τ ∈ altFixingSubgroup S := by
      rw [mem_altFixingSubgroup_iff]
      refine ⟨fun x hx => ?_, ?_⟩
      · have hxu : x ≠ u := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ Finset.mem_insert_of_mem hx)
        have hxv : x ≠ v := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_insert_of_mem hx)
        have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
        simp [τ, Equiv.swap_apply_of_ne_of_ne, hx0, hxu, hxv]
      · simp [τ, Equiv.Perm.sign_swap hu0.symm, Equiv.Perm.sign_swap huv]
    have hfix0 : τ 0 = 0 := hSalt hτ_mem
    have hmove0 : τ 0 = u := by simp [τ, Equiv.swap_apply_of_ne_of_ne hu0.symm hv0.symm]
    exact hu0 (hmove0.symm.trans hfix0)
  have hS_eq : S = {0} := by
    have hsub : ({0} : Finset (Fin 26)) ⊆ S := Finset.singleton_subset_iff.mpr h0_mem
    have hsing : ({0} : Finset (Fin 26)).card = 1 := Finset.card_singleton 0
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  exact ⟨hH_idx, S, hS_eq, hSalt⟩

/-! ### 3. `CountingInvariance`: `atLeastTwoCircuit` on `Fin 5` and `Fin 26` -/

private def unaryLang : Language.{0, 0} where
  Functions := fun _ => PEmpty
  Relations := fun k => if k = 1 then Unit else PEmpty

private def unaryRel : unaryLang.Relations 1 := ()

@[instance_reducible]
private def unaryStruct {n : ℕ} (P : Fin n → Prop) : unaryLang.Structure (Fin n) where
  funMap := fun f => PEmpty.elim f
  RelMap := fun {k} r a => match k, r with | 1, () => P (a 0)

private def atLeastTwoCircuit (n : ℕ) : RelCircuit unaryLang n where
  size := n + 1
  op g := if h : g.val < n then .rel unaryRel (fun _ => ⟨g.val, h⟩) else .threshold 2
  children g := if g.val < n then ∅ else Finset.univ.filter fun h : Fin (n + 1) => h.val < n
  rank g := if g.val < n then 0 else 1
  rank_lt g h hh := by
    by_cases hg : g.val < n
    · simp [hg] at hh
    · simp only [hg, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      simp [hh]
  out := ⟨n, Nat.lt_succ_self n⟩

private def atLeastTwoLift {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (atLeastTwoCircuit n).size) :=
  { toFun := fun g =>
      if h : g.val < n then
        (⟨(π ⟨g.val, h⟩).val, (π ⟨g.val, h⟩).isLt.trans (Nat.lt_succ_self n)⟩ :
          Fin (atLeastTwoCircuit n).size)
      else (⟨n, Nat.lt_succ_self n⟩ : Fin (atLeastTwoCircuit n).size)
    invFun := fun g =>
      if h : g.val < n then
        (⟨(π⁻¹ ⟨g.val, h⟩).val, (π⁻¹ ⟨g.val, h⟩).isLt.trans (Nat.lt_succ_self n)⟩ :
          Fin (atLeastTwoCircuit n).size)
      else (⟨n, Nat.lt_succ_self n⟩ : Fin (atLeastTwoCircuit n).size)
    left_inv := fun g => by
      by_cases h : g.val < n
      · simp [h]
      · have hgn : g.val = n := by have hg : g.val < n + 1 := g.isLt; omega
        simp [Fin.ext_iff, hgn]
    right_inv := fun g => by
      by_cases h : g.val < n
      · simp [h]
      · have hgn : g.val = n := by have hg : g.val < n + 1 := g.isLt; omega
        simp [Fin.ext_iff, hgn] }

private theorem atLeastTwoLift_of_lt {n : ℕ} (π : Equiv.Perm (Fin n))
    {g : Fin (atLeastTwoCircuit n).size} (h : g.val < n) :
    atLeastTwoLift π g =
      (⟨(π ⟨g.val, h⟩).val, (π ⟨g.val, h⟩).isLt.trans (Nat.lt_succ_self n)⟩ :
        Fin (atLeastTwoCircuit n).size) := by
  simp [atLeastTwoLift, h]

private theorem atLeastTwoLift_of_not_lt {n : ℕ} (π : Equiv.Perm (Fin n))
    {g : Fin (atLeastTwoCircuit n).size} (h : ¬ g.val < n) :
    atLeastTwoLift π g = (⟨n, Nat.lt_succ_self n⟩ : Fin (atLeastTwoCircuit n).size) := by
  simp [atLeastTwoLift, h]

private theorem atLeastTwoCircuit_isAut {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (atLeastTwoCircuit n).IsAut π (atLeastTwoLift π) := by
  refine ⟨fun g => ?_, fun g => ?_, atLeastTwoLift_of_not_lt π (lt_irrefl n)⟩
  · by_cases h : g.val < n
    · have hlt : (atLeastTwoLift π g).val < n := by
        rw [atLeastTwoLift_of_lt π h]; exact (π ⟨g.val, h⟩).isLt
      dsimp only [atLeastTwoCircuit]
      split_ifs with h1
      · simp only [GateOp.map]; congr 1; funext _; apply Fin.ext
        change (atLeastTwoLift π g).val = (π ⟨g.val, h⟩).val
        rw [atLeastTwoLift_of_lt π h]
      · exact absurd hlt h1
    · have hnlt : ¬ (atLeastTwoLift π g).val < n := by
        rw [atLeastTwoLift_of_not_lt π h]; exact lt_irrefl n
      dsimp only [atLeastTwoCircuit]
      split_ifs with h1
      · exact absurd h1 hnlt
      · rfl
  · by_cases h : g.val < n
    · have hlt : (atLeastTwoLift π g).val < n := by
        rw [atLeastTwoLift_of_lt π h]; exact (π ⟨g.val, h⟩).isLt
      dsimp only [atLeastTwoCircuit]
      split_ifs with h1
      · simp
      · exact absurd hlt h1
    · have hnlt : ¬ (atLeastTwoLift π g).val < n := by
        rw [atLeastTwoLift_of_not_lt π h]; exact lt_irrefl n
      dsimp only [atLeastTwoCircuit]
      split_ifs with h1
      · exact absurd h1 hnlt
      · ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hy
          let x : Fin (atLeastTwoCircuit n).size :=
            ⟨(π⁻¹ ⟨y.val, hy⟩).val, (π⁻¹ ⟨y.val, hy⟩).isLt.trans (Nat.lt_succ_self n)⟩
          have hx : x.val < n := (π⁻¹ ⟨y.val, hy⟩).isLt
          refine ⟨x, hx, ?_⟩
          change atLeastTwoLift π x = y
          rw [atLeastTwoLift_of_lt π hx]
          exact Fin.ext (by simp [x])
        · rintro ⟨x, hx, rfl⟩
          change (atLeastTwoLift π x).val < n
          rw [atLeastTwoLift_of_lt π hx]
          exact (π ⟨x.val, hx⟩).isLt

private theorem atLeastTwoCircuit_isSymmetric (n : ℕ) : (atLeastTwoCircuit n).IsSymmetric :=
  fun π => ⟨atLeastTwoLift π, atLeastTwoCircuit_isAut π⟩

private theorem bijPebbleWinsForever_of_unaryEquiv {n w : ℕ} (P Q : Fin n → Prop)
    (e : Equiv.Perm (Fin n)) (he : ∀ x, P x ↔ Q (e x)) (a₀ b₀ : Fin w → Fin n) :
    @BijPebbleWinsForever unaryLang (Fin n) (Fin n) (unaryStruct P) (unaryStruct Q) w ∅ a₀ b₀ := by
  rw [BijPebbleWinsForever,
    @genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth unaryLang (Fin n) (Fin n)
      (unaryStruct P) (unaryStruct Q)]
  refine ⟨fun S a b => ∀ i ∈ S, e (a i) = b i,
    @IsGenPebbleBackAndForth.mk FiniteVariable.CountingQuant unaryLang (Fin n) (Fin n)
      (unaryStruct P) (unaryStruct Q) _ _ _ _ _ ?_ ?_,
    fun _ h => False.elim h⟩
  · intro S a b hab
    refine @PartialIsoOn.mk unaryLang (Fin n) (Fin n) (unaryStruct P) (unaryStruct Q) _ S a b
      (fun i hi j hj => by rw [← hab i hi, ← hab j hj, e.injective.eq_iff]) (fun {k} r x hx => ?_)
    cases k with
    | zero => exact PEmpty.elim r
    | succ k' =>
      cases k' with
      | zero =>
        cases r
        change P (a (x 0)) ↔ Q (b (x 0))
        rw [← hab _ (hx 0)]
        exact he (a (x 0))
      | succ _ => exact PEmpty.elim r
  · intro S a b hab i
    refine ⟨e, fun c j hj => ?_⟩
    rcases Set.mem_insert_iff.mp hj with rfl | hj'
    · simp
    · by_cases hji : j = i
      · subst hji; simp
      · simp [hji, hab j hj']

private theorem atLeastTwoCircuit_eval_five (P : Fin 5 → Prop) [DecidablePred P] :
    (atLeastTwoCircuit 5).eval (unaryStruct P) =
      decide (2 ≤ (Finset.univ.filter P).card) := by
  rw [RelCircuit.eval_eq, RelCircuit.evalGate_eq, RelCircuit.trueChildrenCount_eq]
  have hop : (atLeastTwoCircuit 5).op (atLeastTwoCircuit 5).out = .threshold 2 := by
    simp [atLeastTwoCircuit]
  have hch : (atLeastTwoCircuit 5).children (atLeastTwoCircuit 5).out =
      Finset.univ.filter fun h : Fin (atLeastTwoCircuit 5).size => h.val < 5 := rfl
  rw [hop, GateOp.evalCount, hch]
  congr 1; congr 1
  refine Eq.symm (Finset.card_bij
    (fun x _ => (⟨x.val, x.isLt.trans (Nat.lt_succ_self 5)⟩ : Fin (atLeastTwoCircuit 5).size))
    (fun x hx => ?_)
    (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
    (fun g hg => ?_))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨x.isLt, ?_⟩
    rw [RelCircuit.evalGate_eq]
    simp only [atLeastTwoCircuit, x.isLt, ↓reduceDIte, GateOp.evalCount, decide_eq_true_eq]
    exact hx
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    refine ⟨⟨g.val, hg.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
    have hgv := hg.2
    rw [RelCircuit.evalGate_eq] at hgv
    simp only [atLeastTwoCircuit, hg.1, ↓reduceDIte, GateOp.evalCount, decide_eq_true_eq] at hgv
    exact hgv

example :
    let A5 := unaryStruct (n := 5) (fun x => x = 0 ∨ x = 1)
    let B5 := unaryStruct (n := 5) (fun x => x = 2 ∨ x = 3)
    let D5 := unaryStruct (n := 5) (fun x => x = 0)
    let A26 := unaryStruct (n := 26) (fun x => x = 0 ∨ x = 1)
    let B26 := unaryStruct (n := 26) (fun x => x = 2 ∨ x = 3)
    (atLeastTwoCircuit 5).eval A5 = (atLeastTwoCircuit 5).eval B5 ∧
      (atLeastTwoCircuit 5).eval A5 = true ∧
      (atLeastTwoCircuit 5).eval D5 = false ∧
      (atLeastTwoCircuit 26).eval A26 = (atLeastTwoCircuit 26).eval B26 := by
  intro A5 B5 D5 A26 B26
  let e5 : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hwin5 := bijPebbleWinsForever_of_unaryEquiv
    (fun x : Fin 5 => x = 0 ∨ x = 1) (fun x => x = 2 ∨ x = 3) e5
    (fun x => by fin_cases x <;> decide) (fun _ : Fin 2 => 0) (fun _ => 0)
  have hsupp : ∀ g : Fin (atLeastTwoCircuit 5).size,
      ∃ S : Finset (Fin 5), S.card ≤ 1 ∧ (atLeastTwoCircuit 5).IsAltSupport g S := by
    intro g
    by_cases h : g.val < 5
    · refine ⟨{⟨g.val, h⟩}, by simp, fun π hπ => ?_⟩
      rw [RelCircuit.mem_autGateStabilizer_iff]
      refine ⟨atLeastTwoLift π, atLeastTwoCircuit_isAut π, ?_⟩
      have hfix := (mem_altFixingSubgroup_iff.mp hπ).1 ⟨g.val, h⟩ (Finset.mem_singleton_self _)
      rw [atLeastTwoLift_of_lt π h]
      exact Fin.ext (by simpa using congrArg Fin.val hfix)
    · refine ⟨∅, by simp, fun π _ => ?_⟩
      rw [RelCircuit.mem_autGateStabilizer_iff]
      refine ⟨atLeastTwoLift π, atLeastTwoCircuit_isAut π, ?_⟩
      rw [atLeastTwoLift_of_not_lt π h]
      have hglt : g.val < 6 := g.isLt
      exact Fin.ext (by change 5 = g.val; omega)
  let e26 : Equiv.Perm (Fin 26) := Equiv.swap 0 2 * Equiv.swap 1 3
  have he0 : e26 0 = 2 := by decide
  have he1 : e26 1 = 3 := by decide
  have he26 : ∀ x : Fin 26, (x = 0 ∨ x = 1) ↔ (e26 x = 2 ∨ e26 x = 3) := fun x =>
    ⟨fun h => h.elim (fun hx => Or.inl (hx ▸ he0)) (fun hx => Or.inr (hx ▸ he1)),
     fun h => h.elim (fun hx => Or.inl (e26.injective (hx.trans he0.symm)))
       (fun hx => Or.inr (e26.injective (hx.trans he1.symm)))⟩
  have hwin26 := bijPebbleWinsForever_of_unaryEquiv
    (fun x => x = 0 ∨ x = 1) (fun x => x = 2 ∨ x = 3)
    e26 he26 (fun _ : Fin 2 => (0 : Fin 26)) (fun _ => 0)
  exact ⟨eval_eq_of_bijPebbleWinsForever (atLeastTwoCircuit 5) (atLeastTwoCircuit_isSymmetric 5)
      hsupp (by omega) (by omega) A5 B5 (fun _ => 0) (fun _ => 0) hwin5,
    by rw [atLeastTwoCircuit_eval_five]; decide,
    by rw [atLeastTwoCircuit_eval_five]; decide,
    eval_eq_of_size_lt_choose (atLeastTwoCircuit 26) (atLeastTwoCircuit_isSymmetric 26)
      (k := 1) (w := 2) (by omega) (by omega) (by decide) A26 B26 _ _ hwin26⟩

end CslibFrontierTests.Computability.Circuit.Boolean.SymmetricCircuit
