/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Basic
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.FinsetCard

/-!
# Myhill–Nerode and Subset-DP Characterizations of Unknown-Order OBDD Width and Node Count

Establishes the exact combinatorial characterizations backing the Word-RAM subset-DP algorithms for
`PermOBDDWidthMCSP` and `PermOBDDReducedNodeMCSP` (after Friedman–Supowit 1990 and
Sieling–Wegener 1993):

1. Fixed-order Myhill–Nerode theorem (`exists_readOnceProgram_iff_forall_card_subfunctions_le`):
   a Boolean function `f` has a width-`w` read-once branching program in variable order `π` iff
   every prefix `prefixSet π k` induces at most `w` distinct subfunctions on the remaining bits.
2. Exact subset-DP recurrence `widthDP` and equivalence
   `mem_permOBDDWidthMCSP_iff_widthDP_le`.
3. Exact subset-DP recurrence `nodeDP` via `levelNodes`, permutation identity
   `reducedOBDDNodes_comp_perm`, equivalence `mem_permOBDDReducedNodeMCSP_iff_nodeDP_le`, and
   upper bounds `card_subfunctions_compl_le`, `widthDP_le_two_pow`, and `nodeDP_le_two_pow_sub_one`.

## Main definitions

* `Cslib.MCSP.prefixSet`: the first `k` variables queried by a permutation `π`.
* `Cslib.MCSP.widthDP`: subset-DP recurrence for minimum layered OBDD width.
* `Cslib.MCSP.levelNodes`: non-redundant Bryant decision nodes at variable `v` after fixing `S'`.
* `Cslib.MCSP.nodeDP`: subset-DP recurrence for minimum Bryant reduced OBDD decision-node count.

## Main results

* `Cslib.MCSP.exists_readOnceProgram_iff_forall_card_subfunctions_le`
* `Cslib.MCSP.mem_permOBDDWidthMCSP_iff_widthDP_le`
* `Cslib.MCSP.mem_permOBDDReducedNodeMCSP_iff_nodeDP_le`

## Implementation notes

This module is purely combinatorial and imports no Word-RAM machinery. Prefix orderings of an
arbitrary subset `S : Finset (Fin n)` are parameterized by equivalences `σ : Fin S.card ≃ S`,
with private snoc/init helpers (`equiv_snoc_erase`, `equiv_init_erase`) driving induction on
`S.card` for both `widthDP_le_iff` and `nodeDP_le_iff`.
-/

public section

namespace Cslib.MCSP

open Cslib.Circuits.Boolean Cslib.BranchingPrograms Cslib.BitString

section PrefixSets

variable {n : ℕ} (π : Equiv.Perm (Fin n))

/-- The first `k` coordinates read by variable ordering `π : Equiv.Perm (Fin n)`. -/
@[expose] def prefixSet (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin n => j.val < k).image π

theorem mem_prefixSet_iff (k : ℕ) (v : Fin n) :
    v ∈ prefixSet π k ↔ (π.symm v).val < k := by
  simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, h⟩ => by rwa [← h, Equiv.symm_apply_apply],
    fun h => ⟨π.symm v, h, Equiv.apply_symm_apply π v⟩⟩

theorem prefixSet_zero : prefixSet π 0 = ∅ :=
  Finset.ext fun v => by simp [mem_prefixSet_iff]

theorem prefixSet_n : prefixSet π n = Finset.univ :=
  Finset.ext fun v => by simp [mem_prefixSet_iff]

theorem prefixSet_succ {k : ℕ} (hk : k < n) :
    prefixSet π (k + 1) = insert (π ⟨k, hk⟩) (prefixSet π k) := by
  ext v
  simp only [mem_prefixSet_iff, Finset.mem_insert]
  constructor
  · intro hv
    by_cases h : (π.symm v).val = k
    · left
      have : π.symm v = ⟨k, hk⟩ := Fin.ext h
      exact ((Equiv.eq_symm_apply π).mp this.symm).symm
    · exact Or.inr (by omega)
  · rintro (rfl | hv)
    · simp
    · omega

theorem notMem_prefixSet {k : ℕ} (hk : k < n) :
    π ⟨k, hk⟩ ∉ prefixSet π k := by
  simp [mem_prefixSet_iff]

end PrefixSets

/-! ### Fixed-order Myhill–Nerode characterization -/

section ReadOncePrefix

variable {L : ℕ} {S X : Type*} (P : ReadOnceProgram L S X)

private def roPrefixState : ℕ → (Fin L → X) → S
  | 0, _ => P.start
  | m + 1, x =>
    if hm : m < L then P.step ⟨m, hm⟩ (roPrefixState m x) (x ⟨m, hm⟩) else roPrefixState m x

private theorem roPrefixState_zero (x : Fin L → X) : roPrefixState P 0 x = P.start := rfl

private theorem roPrefixState_succ (m : ℕ) (x : Fin L → X) :
    roPrefixState P (m + 1) x =
      if hm : m < L then P.step ⟨m, hm⟩ (roPrefixState P m x) (x ⟨m, hm⟩)
      else roPrefixState P m x :=
  rfl

private theorem roPrefixState_agrees_of_lt (m : ℕ) {x y : Fin L → X}
    (h : ∀ i : Fin L, i.val < m → x i = y i) :
    roPrefixState P m x = roPrefixState P m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [roPrefixState_succ]
    split_ifs with hm
    · rw [ih fun i hi => h i (Nat.lt_succ_of_lt hi), h ⟨m, hm⟩ (Nat.lt_succ_self m)]
    · exact ih fun i hi => h i (Nat.lt_succ_of_lt hi)

private theorem roPrefixState_length (x : Fin L → X) :
    roPrefixState P L x = P.finalState x := by
  suffices h : ∀ m (hm : m ≤ L),
      roPrefixState P m x = Fin.foldl m (fun s i => P.step ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ s
        (x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)) P.start from h L le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [roPrefixState_succ, dite_eq_left (Nat.lt_of_succ_le hm), Fin.foldl_succ_last,
      ih (Nat.le_of_succ_le hm)]
    rfl

end ReadOncePrefix

private theorem eval_eq_of_prefixState_eq {n : ℕ} {S : Type*} (P : ReadOnceProgram n S Bool)
    (k : ℕ) {x y : BitString n}
    (hpref : roPrefixState P k x = roPrefixState P k y)
    (hsuf : ∀ j : Fin n, k ≤ j.val → x j = y j) :
    P.eval x = P.eval y := by
  have hst : ∀ m, k ≤ m → roPrefixState P m x = roPrefixState P m y := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact hpref
    | succ m hkm ih =>
      rw [roPrefixState_succ, roPrefixState_succ, ih]
      split_ifs with hmn
      · rw [hsuf ⟨m, hmn⟩ hkm]
      · rfl
  by_cases hkn : k ≤ n
  · rw [ReadOnceProgram.eval, ReadOnceProgram.eval, ← roPrefixState_length, ← roPrefixState_length,
      hst n hkn]
  · have hge : ∀ (z : BitString n) (m : ℕ), n ≤ m → roPrefixState P m z = P.finalState z := by
      intro z m hm
      induction m, hm using Nat.le_induction with
      | base => exact roPrefixState_length P z
      | succ m hnm ih => rw [roPrefixState_succ, dite_eq_right (by omega), ih]
    rw [ReadOnceProgram.eval, ReadOnceProgram.eval, ← hge x k (by omega), ← hge y k (by omega),
      hpref]

private theorem card_subfunctions_le_of_readOnceProgram {n w : ℕ}
    (f : BooleanFunction n) (π : Equiv.Perm (Fin n))
    (P : ReadOnceProgram n (Fin w) Bool) (hP : ∀ a : BitString n, P.eval (a ∘ π) = f a)
    (k : Fin (n + 1)) :
    (subfunctions f (prefixSet π k.val)ᶜ).card ≤ w := by
  classical
  let S := prefixSet π k.val
  let Y := Sᶜ
  let pick (g : BooleanFunction n) : BitString n :=
    if h : g ∈ subfunctions f Y then Classical.choose (mem_subfunctions.mp h) else fun _ => false
  have hpick : ∀ g ∈ subfunctions f Y, (fun x => f (Y.piecewise x (pick g))) = g := fun g hg => by
    simp only [pick, hg, ↓reduceDIte]
    exact Classical.choose_spec (mem_subfunctions.mp hg)
  have hpref_pw (x z : BitString n) :
      roPrefixState P k.val ((Y.piecewise x z) ∘ π) = roPrefixState P k.val (z ∘ π) := by
    refine roPrefixState_agrees_of_lt P k.val fun j hj => ?_
    have hnotY : π j ∉ Y := by simp [Y, S, mem_prefixSet_iff, hj]
    simp [Function.comp_apply, Finset.piecewise, hnotY]
  -- Inject subfunctions on `Y` into the `w` states reached at layer `k`.
  calc (subfunctions f Y).card
      ≤ (Finset.univ : Finset (Fin w)).card := by
        refine Finset.card_le_card_of_injOn (fun g => roPrefixState P k.val (pick g ∘ π))
          (fun _ _ => Finset.mem_univ _) fun g₁ hg₁ g₂ hg₂ hst => ?_
        rw [← hpick g₁ hg₁, ← hpick g₂ hg₂]
        funext x
        rw [← hP, ← hP]
        refine eval_eq_of_prefixState_eq P k.val ?_ fun j hj => ?_
        · rw [hpref_pw, hpref_pw]
          exact hst
        · have hY : π j ∈ Y := by
            simp only [Y, S, Finset.mem_compl, mem_prefixSet_iff, Equiv.symm_apply_apply]
            omega
          simp [Function.comp_apply, Finset.piecewise, hY]
    _ = w := by simp

private theorem piecewise_update_prefixSet_succ {n : ℕ} (π : Equiv.Perm (Fin n))
    {k : ℕ} (hk : k < n) (x z : BitString n) (b : Bool) :
    (prefixSet π k)ᶜ.piecewise (Function.update x (π ⟨k, hk⟩) b) z =
      (prefixSet π (k + 1))ᶜ.piecewise x (Function.update z (π ⟨k, hk⟩) b) := by
  funext v
  by_cases hv : v = π ⟨k, hk⟩
  · subst hv
    have hmem : π ⟨k, hk⟩ ∈ prefixSet π (k + 1) := by
      rw [prefixSet_succ π hk]
      exact Finset.mem_insert_self _ _
    simp [Finset.piecewise, hmem, notMem_prefixSet π hk]
  · have hiff : v ∈ (prefixSet π (k + 1))ᶜ ↔ v ∈ (prefixSet π k)ᶜ := by
      simp [prefixSet_succ π hk, hv]
    simp only [Finset.piecewise, hiff, Function.update_of_ne hv]

private theorem exists_readOnceProgram_of_forall_card_subfunctions_le {n w : ℕ}
    (f : BooleanFunction n) (π : Equiv.Perm (Fin n))
    (hcard : ∀ k : Fin (n + 1), (subfunctions f (prefixSet π k.val)ᶜ).card ≤ w) :
    ∃ P : ReadOnceProgram n (Fin w) Bool, ∀ a : BitString n, P.eval (a ∘ π) = f a := by
  classical
  -- Step 1: establish `w > 0` from layer `0` and pick embeddings of each layer's subfunctions.
  have h0_card : (subfunctions f (prefixSet π 0)ᶜ).card = 1 := by
    rw [prefixSet_zero, Finset.compl_empty]
    have hsf : subfunctions f Finset.univ = {f} := by
      ext g
      simp only [mem_subfunctions, Finset.mem_singleton]
      exact ⟨fun ⟨_, hz⟩ => hz ▸ funext fun _ => by simp,
        fun h => h ▸ ⟨fun _ => false, funext fun _ => by simp⟩⟩
    rw [hsf, Finset.card_singleton]
  have hw_pos : 0 < w := by
    have h0 : (subfunctions f (prefixSet π 0)ᶜ).card ≤ w := hcard ⟨0, Nat.succ_pos n⟩
    omega
  let w0 : Fin w := ⟨0, hw_pos⟩
  have hex_emb (k : Fin (n + 1)) :
      Nonempty ({g // g ∈ subfunctions f (prefixSet π k.val)ᶜ} ↪ Fin w) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact hcard k)
  let emb (k : Fin (n + 1)) := Classical.choice (hex_emb k)
  let subAt (k : Fin (n + 1)) (a : BitString n) :
      {g // g ∈ subfunctions f (prefixSet π k.val)ᶜ} :=
    ⟨fun x => f ((prefixSet π k.val)ᶜ.piecewise x a), mem_subfunctions.mpr ⟨a, rfl⟩⟩
  have hstep_mem (i : Fin n) (g : {g // g ∈ subfunctions f (prefixSet π i.val)ᶜ}) (b : Bool) :
      (fun x => g.val (Function.update x (π i) b)) ∈
        subfunctions f (prefixSet π (i.val + 1))ᶜ := by
    obtain ⟨z, hz⟩ := mem_subfunctions.mp g.property
    refine mem_subfunctions.mpr ⟨Function.update z (π i) b, funext fun x => ?_⟩
    rw [← hz]
    exact congrArg f (piecewise_update_prefixSet_succ π i.isLt x z b).symm
  -- Step 2: construct the canonical Myhill–Nerode automaton on `Fin w`.
  let P : ReadOnceProgram n (Fin w) Bool :=
    { start := emb ⟨0, Nat.succ_pos n⟩ (subAt ⟨0, Nat.succ_pos n⟩ (fun _ => false))
      step := fun i s b =>
        Function.extend (emb i.castSucc)
          (fun g => emb i.succ ⟨fun x => g.val (Function.update x (π i) b), hstep_mem i g b⟩)
          (fun _ => w0) s
      accept := Function.extend (emb (Fin.last n)) (fun g => g.val (fun _ => false))
        (fun _ => false) }
  -- Step 3: verify by induction on `k` that `P` tracks `emb k (subAt k a)`.
  refine ⟨P, fun a => ?_⟩
  have hpref : ∀ (k : ℕ) (hk : k ≤ n),
      roPrefixState P k (a ∘ π) =
        emb ⟨k, Nat.lt_succ_of_le hk⟩ (subAt ⟨k, Nat.lt_succ_of_le hk⟩ a) := by
    intro k hk
    induction k with
    | zero =>
      rw [roPrefixState_zero]
      refine congrArg (emb ⟨0, Nat.succ_pos n⟩) (Subtype.ext (funext fun x => ?_))
      dsimp only [subAt]
      exact congrArg f (funext fun j => by simp [Finset.piecewise, prefixSet_zero])
    | succ m ih =>
      have hm : m < n := by omega
      rw [roPrefixState_succ, dite_eq_left hm, ih (by omega)]
      change Function.extend (emb (⟨m, hm⟩ : Fin n).castSucc)
        (fun g => emb (⟨m, hm⟩ : Fin n).succ
          ⟨fun x => g.val (Function.update x (π ⟨m, hm⟩) (a (π ⟨m, hm⟩))),
            hstep_mem ⟨m, hm⟩ g (a (π ⟨m, hm⟩))⟩)
        (fun _ => w0) (emb (⟨m, hm⟩ : Fin n).castSucc (subAt (⟨m, hm⟩ : Fin n).castSucc a)) = _
      rw [Function.Injective.extend_apply (emb (⟨m, hm⟩ : Fin n).castSucc).injective]
      refine congrArg (emb ⟨m + 1, Nat.lt_succ_of_le hk⟩) (Subtype.ext (funext fun x => ?_))
      simp only [subAt, Fin.val_castSucc]
      rw [piecewise_update_prefixSet_succ π hm, Function.update_eq_self]
  rw [ReadOnceProgram.eval, ← roPrefixState_length, hpref n le_rfl]
  change Function.extend (emb (Fin.last n)) (fun g => g.val (fun _ => false)) (fun _ => false)
    (emb (Fin.last n) (subAt (Fin.last n) a)) = f a
  rw [Function.Injective.extend_apply (emb (Fin.last n)).injective]
  dsimp only [subAt]
  exact congrArg f (funext fun j => by simp [Finset.piecewise, prefixSet_n])

/-- **Myhill–Nerode characterization of fixed-order `ReadOnceProgram` width**: a Boolean function
`f` on `n` bits is computed by a width-`w` read-once program in variable order `π` if and only if
every prefix `prefixSet π k` induces at most `w` distinct subfunctions on the remaining variables.
-/
theorem exists_readOnceProgram_iff_forall_card_subfunctions_le {n w : ℕ}
    (f : BooleanFunction n) (π : Equiv.Perm (Fin n)) :
    (∃ P : ReadOnceProgram n (Fin w) Bool, ∀ a : BitString n, P.eval (a ∘ π) = f a) ↔
      ∀ k : Fin (n + 1), (subfunctions f (prefixSet π k.val)ᶜ).card ≤ w :=
  ⟨fun ⟨P, hP⟩ => card_subfunctions_le_of_readOnceProgram f π P hP,
    exists_readOnceProgram_of_forall_card_subfunctions_le f π⟩

/-! ### Subset-DP recurrence for unknown-order OBDD width -/

/-- Exact subset-DP recurrence for minimum layered OBDD width across all orderings of `S`. -/
@[expose] def widthDP {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) : ℕ :=
  if h : S.Nonempty then
    max (subfunctions f Sᶜ).card
      (S.attach.inf' (Finset.attach_nonempty_iff.mpr h) fun i =>
        have : (S.erase i.val).card < S.card := Finset.card_erase_lt_of_mem i.property
        widthDP f (S.erase i.val))
  else
    (subfunctions f Sᶜ).card
termination_by S.card

theorem widthDP_empty {n : ℕ} (f : BooleanFunction n) :
    widthDP f ∅ = (subfunctions f Finset.univ).card := by
  rw [widthDP]
  simp

theorem widthDP_eq_of_nonempty {n : ℕ} (f : BooleanFunction n) {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    widthDP f S = max (subfunctions f Sᶜ).card (S.inf' hS fun i => widthDP f (S.erase i)) := by
  rw [widthDP, dite_eq_left hS]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hS _ fun i hi => ?_
    exact Finset.inf'_le (f := fun j : {x // x ∈ S} => widthDP f (S.erase j.val))
      (Finset.mem_attach S ⟨i, hi⟩)
  · refine Finset.le_inf' (Finset.attach_nonempty_iff.mpr hS) _ fun j _ => ?_
    exact Finset.inf'_le (f := fun i => widthDP f (S.erase i)) j.property

/-- Equivalence between `Fin n` and the subtype of `Finset.univ : Finset (Fin n)`. -/
private def equivFinsetUniv (n : ℕ) : Fin n ≃ (Finset.univ : Finset (Fin n)) where
  toFun x := ⟨x, Finset.mem_univ x⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl

private theorem equiv_snoc_erase {n m : ℕ} {S : Finset (Fin n)} (hm : S.card = m + 1)
    {v : Fin n} (hvS : v ∈ S) (σ' : Fin m ≃ S.erase v) :
    ∃ σ : Fin (m + 1) ≃ S,
      (σ (Fin.last m)).val = v ∧
      (∀ k : Fin m, (σ k.castSucc).val = (σ' k).val) ∧
      (∀ k ≤ m,
        ((Finset.univ.filter fun j : Fin (m + 1) => j.val < k).image fun j => (σ j).val) =
          (Finset.univ.filter fun j : Fin m => j.val < k).image fun j => (σ' j).val) ∧
      ((Finset.univ.filter fun j : Fin (m + 1) => j.val < m).image fun j => (σ j).val) =
        S.erase v ∧
      ((Finset.univ.filter fun j : Fin (m + 1) => j.val < m + 1).image fun j => (σ j).val) = S := by
  classical
  let toFun : Fin (m + 1) → S := fun j =>
    if h : j.val < m then
      let u := σ' ⟨j.val, h⟩
      ⟨u.val, Finset.mem_of_mem_erase u.property⟩
    else ⟨v, hvS⟩
  have hinj : Function.Injective toFun := by
    intro j₁ j₂ h
    dsimp only [toFun] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (Fin.mk.inj (σ'.injective (Subtype.ext (Subtype.mk.inj h))))
    · have hmem := (σ' ⟨j₁.val, h1⟩).property
      rw [congrArg Subtype.val h] at hmem
      exact absurd rfl (Finset.mem_erase.mp hmem).1
    · have hmem := (σ' ⟨j₂.val, h2⟩).property
      rw [← congrArg Subtype.val h] at hmem
      exact absurd rfl (Finset.mem_erase.mp hmem).1
    · exact Fin.ext (by omega)
  let σ : Fin (m + 1) ≃ S := Equiv.ofBijective toFun
    ((Fintype.bijective_iff_injective_and_card toFun).mpr
      ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe, hm]⟩)
  refine ⟨σ, by simp [σ, toFun], fun k => by simp [σ, toFun, k.isLt], fun k hk => ?_, ?_, ?_⟩
  · ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, h⟩ =>
        ⟨⟨j.val, by omega⟩, hj, by simpa [σ, toFun, show j.val < m by omega] using h⟩,
      fun ⟨j, hj, h⟩ =>
        ⟨⟨j.val, by omega⟩, hj, by simpa [σ, toFun, show j.val < m by omega] using h⟩⟩
  · ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      simp only [σ, Equiv.ofBijective_apply, toFun, hj, ↓reduceDIte]
      exact (σ' ⟨j.val, hj⟩).property
    · intro hu
      let j' := σ'.symm ⟨u, hu⟩
      exact ⟨⟨j'.val, by omega⟩, j'.isLt, by simp [σ, toFun, j'.isLt, j']⟩
  · ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, _, h⟩ => h ▸ (σ j).property,
      fun hu => ⟨σ.symm ⟨u, hu⟩, (σ.symm _).isLt, by simp⟩⟩

private theorem equiv_init_erase {n m : ℕ} {S : Finset (Fin n)} (hm : S.card = m + 1)
    (σ : Fin (m + 1) ≃ S) :
    ∃ (_ : (σ (Fin.last m)).val ∈ S) (σ' : Fin m ≃ S.erase (σ (Fin.last m)).val),
      (∀ k : Fin m, (σ' k).val = (σ k.castSucc).val) ∧
      (∀ k ≤ m,
        ((Finset.univ.filter fun j : Fin m => j.val < k).image fun j => (σ' j).val) =
          (Finset.univ.filter fun j : Fin (m + 1) => j.val < k).image fun j => (σ j).val) ∧
      ((Finset.univ.filter fun j : Fin (m + 1) => j.val < m).image fun j => (σ j).val) =
        S.erase (σ (Fin.last m)).val ∧
      ((Finset.univ.filter fun j : Fin (m + 1) => j.val < m + 1).image fun j => (σ j).val) = S := by
  classical
  set v : Fin n := (σ (Fin.last m)).val
  have hvS : v ∈ S := (σ (Fin.last m)).property
  have hcard_erase : (S.erase v).card = m := by finset_card
  let toFun' : Fin m → S.erase v := fun j =>
    let u := σ j.castSucc
    ⟨u.val, Finset.mem_erase.mpr ⟨fun heq => by
      have hval := σ.injective (Subtype.ext heq)
      fin_index, u.property⟩⟩
  have hinj' : Function.Injective toFun' := fun j₁ j₂ h => by
    have hval := σ.injective (Subtype.ext (Subtype.mk.inj h))
    fin_index
  let σ' : Fin m ≃ S.erase v := Equiv.ofBijective toFun'
    ((Fintype.bijective_iff_injective_and_card toFun').mpr
      ⟨hinj', by rw [Fintype.card_fin, Fintype.card_coe, hcard_erase]⟩)
  refine ⟨hvS, σ', fun _ => rfl, fun k hk => ?_, ?_, ?_⟩
  · ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, h⟩ => ⟨j.castSucc, hj, h⟩, fun ⟨j, hj, h⟩ => ⟨⟨j.val, by omega⟩, hj, h⟩⟩
  · ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact Finset.mem_erase.mpr ⟨fun heq => by
        have hval := σ.injective (Subtype.ext heq)
        fin_index, (σ j).property⟩
    · intro hu
      obtain ⟨hne, huS⟩ := Finset.mem_erase.mp hu
      let j := σ.symm ⟨u, huS⟩
      have hjne : j ≠ Fin.last m := fun h => hne (by
        have := congrArg (fun a => (σ a).val) h
        simpa [j, v] using this)
      exact ⟨j, by fin_index, by simp [j]⟩
  · ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, _, h⟩ => h ▸ (σ j).property,
      fun hu => ⟨σ.symm ⟨u, hu⟩, (σ.symm _).isLt, by simp⟩⟩

private def permToUnivEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃
      (Fin (Finset.univ : Finset (Fin n)).card ≃ (Finset.univ : Finset (Fin n))) :=
  Equiv.equivCongr (finCongr (by simp)).symm (equivFinsetUniv n)

private theorem prefixSet_eq_filter_image (n k : ℕ) (π : Equiv.Perm (Fin n)) :
    ((Finset.univ.filter fun j : Fin (Finset.univ : Finset (Fin n)).card =>
      j.val < k).image fun j => (permToUnivEquiv n π j).val) = prefixSet π k := by
  ext v
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_prefixSet_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    change (π.symm (π (finCongr (by simp) j))).val < k
    rwa [Equiv.symm_apply_apply]
  · intro hv
    refine ⟨(finCongr (by simp)).symm (π.symm v), hv, ?_⟩
    change π (finCongr (by simp) ((finCongr (by simp)).symm (π.symm v))) = v
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem widthDP_le_iff {n w : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) :
    widthDP f S ≤ w ↔
      ∃ σ : Fin S.card ≃ S,
        ∀ k : Fin (S.card + 1),
          (subfunctions f ((Finset.univ.filter fun j : Fin S.card => j.val < k.val).image
            fun j => (σ j).val)ᶜ).card ≤ w := by
  classical
  generalize hm : S.card = m
  induction m generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hm
    subst hS
    rw [widthDP_empty]
    constructor
    · intro h
      refine ⟨Equiv.equivOfIsEmpty _ _, fun k => ?_⟩
      simpa using h
    · rintro ⟨_, h⟩
      simpa using h ⟨0, Nat.succ_pos 0⟩
  | succ m ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [widthDP_eq_of_nonempty f hne, max_le_iff, Finset.inf'_le_iff]
    constructor
    · rintro ⟨hScard, v, hvS, hprev⟩
      have hcard_erase : (S.erase v).card = m := by simpa [hm] using Finset.card_erase_of_mem hvS
      obtain ⟨σ', hσ'⟩ := (ih (S.erase v) hcard_erase).mp hprev
      obtain ⟨σ, _, _, himg_le, _, himg_all⟩ := equiv_snoc_erase hm hvS σ'
      refine ⟨σ, fun k => ?_⟩
      by_cases hk : k.val ≤ m
      · simpa only [himg_le k.val hk] using hσ' ⟨k.val, by omega⟩
      · simpa only [show k.val = m + 1 by omega, himg_all] using hScard
    · rintro ⟨σ, hσ⟩
      obtain ⟨hvS, σ', _, himg_le, _, himg_all⟩ := equiv_init_erase hm σ
      have hScard : (subfunctions f Sᶜ).card ≤ w := by
        simpa only [himg_all] using hσ ⟨m + 1, Nat.lt_succ_self _⟩
      have hcard_erase : (S.erase (σ (Fin.last m)).val).card = m := by
        simp [hm]
      refine ⟨hScard, _, hvS, (ih _ hcard_erase).mpr ⟨σ', fun k => ?_⟩⟩
      simpa only [himg_le k.val (by omega)] using hσ ⟨k.val, by omega⟩

theorem mem_permOBDDWidthMCSP_iff_widthDP_le (x : MCSP.Instance) :
    x ∈ PermOBDDWidthMCSP ↔ widthDP x.function Finset.univ ≤ x.threshold := by
  rw [PermOBDDWidthMCSP, Set.mem_ofPred_eq, widthDP_le_iff]
  constructor
  · rintro ⟨π, P, hP⟩
    have hcard := (exists_readOnceProgram_iff_forall_card_subfunctions_le x.function π).mp ⟨P, hP⟩
    refine ⟨permToUnivEquiv x.arity π, fun k => ?_⟩
    rw [prefixSet_eq_filter_image x.arity k.val π]
    exact hcard ⟨k.val, by simpa using k.isLt⟩
  · rintro ⟨σ, hσ⟩
    let π := (permToUnivEquiv x.arity).symm σ
    refine ⟨π, (exists_readOnceProgram_iff_forall_card_subfunctions_le x.function π).mpr
      fun k => ?_⟩
    rw [← prefixSet_eq_filter_image x.arity k.val π, Equiv.apply_symm_apply]
    exact hσ ⟨k.val, by simp [k.isLt]⟩

/-! ### Subset-DP recurrence for Bryant reduced OBDD decision nodes -/

/-- Number of non-redundant Bryant OBDD decision nodes at variable `v` given fixed prefix `S'`. -/
@[expose] def levelNodes {n : ℕ} (f : BooleanFunction n) (S' : Finset (Fin n)) (v : Fin n) : ℕ :=
  ((subfunctions f S'ᶜ).filter fun h =>
    ∃ x : BitString n, h (Function.update x v false) ≠ h (Function.update x v true)).card

/-- Exact subset-DP recurrence for minimum reduced OBDD decision-node count across all orderings
of `S`. -/
@[expose] def nodeDP {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) : ℕ :=
  if h : S.Nonempty then
    S.attach.inf' (Finset.attach_nonempty_iff.mpr h) fun v =>
      have : (S.erase v.val).card < S.card := Finset.card_erase_lt_of_mem v.property
      nodeDP f (S.erase v.val) + levelNodes f (S.erase v.val) v.val
  else 0
termination_by S.card

theorem nodeDP_empty {n : ℕ} (f : BooleanFunction n) : nodeDP f ∅ = 0 := by
  simp [nodeDP]

theorem nodeDP_eq_of_nonempty {n : ℕ} (f : BooleanFunction n) {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    nodeDP f S = S.inf' hS fun v => nodeDP f (S.erase v) + levelNodes f (S.erase v) v := by
  rw [nodeDP, dite_eq_left hS]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hS _ fun v hv => ?_
    exact Finset.inf'_le
      (f := fun u : {x // x ∈ S} => nodeDP f (S.erase u.val) + levelNodes f (S.erase u.val) u.val)
      (Finset.mem_attach S ⟨v, hv⟩)
  · refine Finset.le_inf' (Finset.attach_nonempty_iff.mpr hS) _ fun u _ => ?_
    exact Finset.inf'_le (f := fun v => nodeDP f (S.erase v) + levelNodes f (S.erase v) v)
      u.property

theorem reducedOBDDNodes_comp_perm {n : ℕ} (f : BooleanFunction n)
    (π : Equiv.Perm (Fin n)) :
    reducedOBDDNodes (fun a => f (a ∘ π.symm)) =
      ∑ i : Fin n, levelNodes f (prefixSet π i.val) (π i) := by
  unfold reducedOBDDNodes levelNodes
  refine Finset.sum_congr rfl fun i _ => ?_
  let Y₁ : Finset (Fin n) := Finset.univ.filter fun j : Fin n => i.val ≤ j.val
  let Y₂ : Finset (Fin n) := (prefixSet π i.val)ᶜ
  have hY : ∀ j : Fin n, j ∈ Y₁ ↔ π j ∈ Y₂ := fun j => by
    have h1 : j ∈ Y₁ ↔ i.val ≤ j.val := by simp [Y₁]
    have h2 : π j ∈ Y₂ ↔ ¬j.val < i.val := by simp [Y₂, mem_prefixSet_iff]
    rw [h1, h2]
    omega
  -- Biject non-redundant subfunctions at level `i` via precomposition with `π`.
  refine Finset.card_bij (fun h _ => fun a => h (a ∘ π)) ?_ ?_ ?_
  · intro h hh
    obtain ⟨hh_sub, x, hx⟩ := Finset.mem_filter.mp hh
    obtain ⟨z, rfl⟩ := mem_subfunctions.mp hh_sub
    refine Finset.mem_filter.mpr ⟨mem_subfunctions.mpr ⟨z ∘ π.symm, funext fun a => ?_⟩,
      x ∘ π.symm, ?_⟩
    · congr 1
      funext v
      have hiff : v ∈ Y₂ ↔ π.symm v ∈ Y₁ := by
        simpa only [Equiv.apply_symm_apply] using (hY (π.symm v)).symm
      by_cases hv : v ∈ Y₂
      · have hv1 : π.symm v ∈ Y₁ := hiff.mp hv
        change Y₂.piecewise a (z ∘ π.symm) v = Y₁.piecewise (a ∘ π) z (π.symm v)
        simp [Finset.piecewise, hv, hv1]
      · have hv1 : π.symm v ∉ Y₁ := fun h => hv (hiff.mpr h)
        change Y₂.piecewise a (z ∘ π.symm) v = Y₁.piecewise (a ∘ π) z (π.symm v)
        simp [Finset.piecewise, hv, hv1]
    · have hupd (b : Bool) : Function.update (x ∘ π.symm) (π i) b ∘ π = Function.update x i b := by
        funext j
        by_cases hj : j = i
        · simp [hj]
        · have hne : π j ≠ π i := fun h => hj (π.injective h)
          simp [hj, hne]
      simpa only [hupd] using hx
  · intro h₁ _ h₂ _ heq
    funext a
    have hcomp : (a ∘ π.symm) ∘ π = a := funext fun j => by simp [Function.comp_apply]
    have := congrFun heq (a ∘ π.symm)
    rwa [hcomp] at this
  · intro h hh
    obtain ⟨hh_sub, x, hx⟩ := Finset.mem_filter.mp hh
    obtain ⟨z, rfl⟩ := mem_subfunctions.mp hh_sub
    refine ⟨fun a => f (Y₂.piecewise (a ∘ π.symm) z), Finset.mem_filter.mpr ⟨?_, x ∘ π, ?_⟩,
      funext fun a => by simp [Y₂, Function.comp_assoc]⟩
    · rw [mem_subfunctions]
      refine ⟨z ∘ π, funext fun a => ?_⟩
      congr 1
      funext v
      have hiff : v ∈ Y₂ ↔ π.symm v ∈ Y₁ := by
        simpa only [Equiv.apply_symm_apply] using (hY (π.symm v)).symm
      by_cases hv : v ∈ Y₂
      · have hv1 : π.symm v ∈ Y₁ := hiff.mp hv
        change Y₁.piecewise a (z ∘ π) (π.symm v) = Y₂.piecewise (a ∘ π.symm) z v
        simp [Finset.piecewise, hv, hv1]
      · have hv1 : π.symm v ∉ Y₁ := fun h => hv (hiff.mpr h)
        change Y₁.piecewise a (z ∘ π) (π.symm v) = Y₂.piecewise (a ∘ π.symm) z v
        simp [Finset.piecewise, hv, hv1]
    · have hupd (b : Bool) : Function.update (x ∘ π) i b ∘ π.symm = Function.update x (π i) b := by
        funext v
        by_cases hv : v = π i
        · simp [hv]
        · have hne : π.symm v ≠ i := fun h => hv (π.apply_symm_apply v ▸ congrArg π h)
          simp [hv, hne]
      simpa only [hupd] using hx

theorem nodeDP_le_iff {n s : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) :
    nodeDP f S ≤ s ↔
      ∃ σ : Fin S.card ≃ S,
        ∑ k : Fin S.card,
          levelNodes f
            ((Finset.univ.filter fun j : Fin S.card => j.val < k.val).image fun j => (σ j).val)
            (σ k).val ≤ s := by
  classical
  generalize hm : S.card = m
  induction m generalizing S s with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hm
    subst hS
    rw [nodeDP_empty]
    exact ⟨fun _ => ⟨Equiv.equivOfIsEmpty _ _, by simp⟩, fun _ => Nat.zero_le _⟩
  | succ m ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [nodeDP_eq_of_nonempty f hne, Finset.inf'_le_iff]
    -- Align the prefix sum over `Fin m` across snoc / init orderings.
    have hsum_cast {σ : Fin (m + 1) ≃ S} {v : Fin n} {σ' : Fin m ≃ S.erase v}
        (hcast : ∀ k : Fin m, (σ k.castSucc).val = (σ' k).val)
        (himg_le : ∀ k ≤ m,
          ((Finset.univ.filter fun j : Fin (m + 1) => j.val < k).image fun j => (σ j).val) =
            (Finset.univ.filter fun j : Fin m => j.val < k).image fun j => (σ' j).val) :
        (∑ k : Fin m, levelNodes f
          ((Finset.univ.filter fun j : Fin (m + 1) => j.val < k.castSucc.val).image
            fun j => (σ j).val) (σ k.castSucc).val) =
          ∑ k : Fin m, levelNodes f
            ((Finset.univ.filter fun j : Fin m => j.val < k.val).image fun j => (σ' j).val)
            (σ' k).val :=
      Finset.sum_congr rfl fun k _ => by rw [hcast k, Fin.val_castSucc, himg_le k.val k.isLt.le]
    constructor
    · rintro ⟨v, hvS, hle⟩
      have hcard_erase : (S.erase v).card = m := by finset_card
      obtain ⟨σ', hσ'⟩ := (ih (S.erase v) (s := nodeDP f (S.erase v)) hcard_erase).mp le_rfl
      obtain ⟨σ, hlast, hcast, himg_le, himg_m, _⟩ := equiv_snoc_erase hm hvS σ'
      refine ⟨σ, ?_⟩
      rw [Fin.sum_univ_castSucc, hsum_cast hcast himg_le, hlast, Fin.val_last, himg_m]
      omega
    · rintro ⟨σ, hσ⟩
      obtain ⟨hvS, σ', hcast, himg_le, himg_m, _⟩ := equiv_init_erase hm σ
      let v : Fin n := (σ (Fin.last m)).val
      have hcard_erase : (S.erase v).card = m := by finset_card
      rw [Fin.sum_univ_castSucc, Fin.val_last, himg_m,
        hsum_cast (fun k => (hcast k).symm) (fun k hk => (himg_le k hk).symm)] at hσ
      have hdp := (ih (S.erase v) hcard_erase).mpr ⟨σ', le_rfl⟩
      refine ⟨v, hvS, ?_⟩
      dsimp only [v] at hdp ⊢
      omega

theorem mem_permOBDDReducedNodeMCSP_iff_nodeDP_le (x : MCSP.Instance) :
    x ∈ PermOBDDReducedNodeMCSP ↔ nodeDP x.function Finset.univ ≤ x.threshold := by
  rw [PermOBDDReducedNodeMCSP, Set.mem_ofPred_eq, nodeDP_le_iff]
  let eCard : Fin (Finset.univ : Finset (Fin x.arity)).card ≃ Fin x.arity := finCongr (by simp)
  have hsum_eq (π : Equiv.Perm (Fin x.arity)) :
      ∑ k : Fin (Finset.univ : Finset (Fin x.arity)).card,
        levelNodes x.function
          ((Finset.univ.filter fun j : Fin (Finset.univ : Finset (Fin x.arity)).card =>
            j.val < k.val).image fun j => (permToUnivEquiv x.arity π j).val)
          (permToUnivEquiv x.arity π k).val =
        ∑ i : Fin x.arity, levelNodes x.function (prefixSet π i.val) (π i) :=
    Finset.sum_bij (fun k _ => eCard k) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => eCard.injective h)
      (fun i _ => ⟨eCard.symm i, Finset.mem_univ _, Equiv.apply_symm_apply eCard i⟩)
      fun k _ => by
        rw [prefixSet_eq_filter_image x.arity k.val π]
        rfl
  constructor
  · rintro ⟨π, hπ⟩
    rw [reducedOBDDNodes_comp_perm] at hπ
    refine ⟨permToUnivEquiv x.arity π, ?_⟩
    rwa [hsum_eq π]
  · rintro ⟨σ, hσ⟩
    refine ⟨(permToUnivEquiv x.arity).symm σ, ?_⟩
    rw [reducedOBDDNodes_comp_perm, ← hsum_eq, Equiv.apply_symm_apply]
    exact hσ

/-! ### Cardinality and DP upper bounds -/

section Bounds

variable {n : ℕ} (f : BooleanFunction n)

theorem card_subfunctions_compl_le (S : Finset (Fin n)) :
    (subfunctions f Sᶜ).card ≤ 2 ^ S.card := by
  classical
  let proj : (S → Bool) → BooleanFunction n := fun z x =>
    f (Sᶜ.piecewise x (fun i => if h : i ∈ S then z ⟨i, h⟩ else false))
  have hsub : subfunctions f Sᶜ ⊆ Finset.univ.image proj := by
    intro g hg
    obtain ⟨z, rfl⟩ := mem_subfunctions.mp hg
    refine Finset.mem_image.mpr ⟨fun i => z i.val, Finset.mem_univ _, funext fun x => ?_⟩
    dsimp only [proj]
    congr 1
    funext i
    by_cases hi : i ∈ S <;> simp [Finset.piecewise, hi]
  calc (subfunctions f Sᶜ).card
      ≤ (Finset.univ.image proj).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (S → Bool)).card := Finset.card_image_le
    _ = 2 ^ S.card := by simp

theorem widthDP_le_two_pow (T : Finset (Fin n)) :
    widthDP f T ≤ 2 ^ n := by
  generalize hk : T.card = k
  induction k generalizing T with
  | zero =>
    obtain rfl : T = ∅ := Finset.card_eq_zero.mp hk
    rw [widthDP_empty]
    have hsf : subfunctions f Finset.univ = {f} := by
      ext g
      simp only [mem_subfunctions, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ => h ▸ funext fun _ => by simp,
        fun h => ⟨fun _ => false, h ▸ funext fun _ => by simp⟩⟩
    rw [hsf, Finset.card_singleton]
    exact Nat.one_le_two_pow
  | succ k ih =>
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    rw [widthDP_eq_of_nonempty f hne, max_le_iff]
    refine ⟨(card_subfunctions_compl_le f T).trans (Nat.pow_le_pow_right Nat.two_pos
      ((Finset.card_le_univ T).trans_eq (Fintype.card_fin n))), ?_⟩
    obtain ⟨v, hv⟩ := hne
    exact (Finset.inf'_le (f := fun i => widthDP f (T.erase i)) hv).trans
      (ih (T.erase v) (by simpa [hk] using Finset.card_erase_of_mem hv))

theorem nodeDP_le_two_pow_sub_one (S : Finset (Fin n)) :
    nodeDP f S ≤ 2 ^ S.card - 1 := by
  generalize hm : S.card = m
  induction m generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hm
    simp [hS, nodeDP_empty]
  | succ m ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [nodeDP_eq_of_nonempty f hne]
    obtain ⟨v, hvS⟩ := hne
    refine (Finset.inf'_le
      (f := fun v => nodeDP f (S.erase v) + levelNodes f (S.erase v) v) hvS).trans ?_
    have hcard_erase : (S.erase v).card = m := by simpa [hm] using Finset.card_erase_of_mem hvS
    have hih := ih (S.erase v) hcard_erase
    have hlev : levelNodes f (S.erase v) v ≤ 2 ^ m := by
      calc levelNodes f (S.erase v) v
          ≤ (subfunctions f (S.erase v)ᶜ).card := Finset.card_filter_le _ _
        _ ≤ 2 ^ (S.erase v).card := card_subfunctions_compl_le f (S.erase v)
        _ = 2 ^ m := by rw [hcard_erase]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ]
    omega

end Bounds

end Cslib.MCSP
